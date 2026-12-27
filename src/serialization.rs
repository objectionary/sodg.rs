// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use std::fmt::{self, Formatter};
use std::fs;
use std::marker::PhantomData;
use std::path::Path;
use std::time::Instant;

use anyhow::{Context as _, Result};
use log::trace;
use serde::de::{Error as _, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};

use crate::{Cell, Hex, Kind, Label, Sodg};

// Decode entries without trusting a map's length hint or inserting into a bounded map.
struct Entries<K, V>(PhantomData<(K, V)>);

impl<'de, K: Deserialize<'de>, V: Deserialize<'de>> Visitor<'de> for Entries<K, V> {
    type Value = Vec<(K, V)>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a map")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut access: M) -> Result<Self::Value, M::Error> {
        let mut entries = Vec::new();
        while let Some(entry) = access.next_entry()? {
            entries.push(entry);
        }
        Ok(entries)
    }
}

pub fn deserialize_cells<'de, D: Deserializer<'de>, const N: usize>(
    deserializer: D,
) -> Result<emap::Map<Cell<N>>, D::Error> {
    let mut entries = deserializer.deserialize_map(Entries::<usize, Cell<N>>(PhantomData))?;
    entries.sort_unstable_by_key(|(id, _)| *id);
    // Every capacity slot is serialized, including cells that have not been made.
    if entries.iter().enumerate().any(|(id, (key, _))| id != *key) {
        return Err(D::Error::custom(
            "Cell IDs must be unique and contiguous from zero",
        ));
    }
    let mut cells = emap::Map::with_capacity_none(entries.len());
    for (id, cell) in entries {
        cells.insert(id, cell);
    }
    Ok(cells)
}

// Borrow the name, to check its length against the input before allocating memory.
pub fn deserialize_lambda<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<String>, D::Error> {
    Ok(Option::<&'de str>::deserialize(deserializer)?.map(ToOwned::to_owned))
}

pub fn deserialize_edges<'de, D: Deserializer<'de>, const N: usize>(
    deserializer: D,
) -> Result<micromap::Map<Label, usize, N>, D::Error> {
    let entries = deserializer.deserialize_map(Entries::<Label, usize>(PhantomData))?;
    let mut edges = micromap::Map::new();
    for (label, target) in entries {
        match edges.checked_insert(label, target) {
            Some(None) => (),
            Some(Some(_)) => return Err(D::Error::custom("Duplicate edge label")),
            None => return Err(D::Error::custom("Too many edges for cell capacity")),
        }
    }
    Ok(edges)
}

impl<const N: usize> Sodg<N> {
    /// Save the entire [`Sodg`] into a binary file.
    ///
    /// The entire [`Sodg`] can be restored from the file.
    /// The function returns the size of the file just saved. In order
    /// to restore from the file, use [`Sodg::load`].
    ///
    /// # Errors
    ///
    /// If impossible to save, an error will be returned.
    pub fn save(&self, path: &Path) -> Result<usize> {
        let start = Instant::now();
        let bytes: Vec<u8> = bincode::serde::encode_to_vec(self, bincode::config::legacy())
            .context("Failed to serialize")?;
        let size = bytes.len();
        fs::write(path, bytes).with_context(|| format!("Can't write to {}", path.display()))?;
        trace!(
            "Serialized {} cells ({} bytes) to {} in {:?}",
            self.len(),
            size,
            path.display(),
            start.elapsed(),
        );
        Ok(size)
    }

    /// Load the entire [`Sodg`] from a binary file previously
    /// created by [`Sodg::save`].
    ///
    /// # Errors
    ///
    /// If impossible to load, an error will be returned.
    pub fn load(path: &Path) -> Result<Self> {
        let start = Instant::now();
        let bytes =
            fs::read(path).with_context(|| format!("Can't read from {}", path.display()))?;
        let size = bytes.len();
        let (sodg, used): (Self, usize) =
            bincode::serde::borrow_decode_from_slice(&bytes, bincode::config::legacy())
                .with_context(|| format!("Can't deserialize from {}", path.display()))?;
        if used != size {
            anyhow::bail!(
                "Unexpected {} trailing bytes in {}",
                size - used,
                path.display()
            );
        }
        sodg.validate_loaded()
            .with_context(|| format!("Invalid graph in {}", path.display()))?;
        trace!(
            "Deserialized {} cells ({} bytes) from {} in {:?}",
            sodg.len(),
            size,
            path.display(),
            start.elapsed()
        );
        Ok(sodg)
    }

    fn validate_loaded(&self) -> Result<()> {
        let capacity = self.cells.capacity();
        anyhow::ensure!(
            self.next_c <= capacity,
            "Cell cursor exceeds graph capacity"
        );
        for (id, cell) in self.cells.iter() {
            anyhow::ensure!(!cell.made || id < self.next_c, "Cell cursor precedes c{id}");
            if let Some(Hex::Bytes(bytes, len)) = &cell.data {
                anyhow::ensure!(*len <= bytes.len(), "Invalid inline data length in c{id}");
            }
            for (_, target) in &cell.edges {
                anyhow::ensure!(*target < capacity, "Edge from c{id} exceeds graph capacity");
            }
            let kind_label = match cell.kind {
                Kind::Dispatch(label) | Kind::Application(label) => Some(label),
                _ => None,
            };
            for label in cell
                .attrs
                .iter()
                .chain(cell.edges.keys())
                .chain(kind_label.iter())
            {
                if let Label::Str(bytes) = label {
                    let len = bytes
                        .iter()
                        .position(|byte| *byte == 0)
                        .unwrap_or(bytes.len());
                    std::str::from_utf8(&bytes[..len])
                        .with_context(|| format!("Invalid UTF-8 label in c{id}"))?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::str::FromStr as _;

    use rstest::rstest;
    use tempfile::TempDir;

    use super::*;
    use crate::{Hex, Label};

    #[test]
    fn can_save() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        g.formation(&[]);
        g.put(0, Label::from_str("foo").unwrap(), 1);
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        g.save(file.as_path()).unwrap();
        assert!(file.metadata().unwrap().len() > 0);
    }

    #[test]
    fn rejects_trailing_bytes() {
        let mut g: Sodg<1> = Sodg::empty(100);
        g.formation(&[]);
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        g.save(file.as_path()).unwrap();
        let mut bytes = fs::read(&file).unwrap();
        bytes.push(42);
        fs::write(&file, bytes).unwrap();
        assert!(Sodg::<1>::load(file.as_path()).is_err());
    }

    #[rstest]
    #[case(vec![1])]
    #[case(vec![6_629_298_651_489_370_112])]
    #[case(vec![usize::MAX])]
    #[case(vec![0, 0])]
    #[case(vec![0, 2])]
    fn rejects_invalid_cell_ids(#[case] ids: Vec<usize>) {
        let g: Sodg<1> = Sodg::empty(1);
        let cell = g.cells.get(0).unwrap();
        let entries: Vec<_> = ids.into_iter().map(|id| (id, cell)).collect();
        // A sequence of key/value tuples has the same legacy bincode layout as a map.
        let bytes =
            bincode::serde::encode_to_vec(&(entries, 0_usize), bincode::config::legacy()).unwrap();
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("invalid.sodg");
        fs::write(&file, bytes).unwrap();
        assert!(Sodg::<1>::load(&file).is_err());
    }

    #[rstest]
    #[case(1)]
    #[case(usize::MAX >> 1)]
    #[case(usize::MAX)]
    fn rejects_lambda_longer_than_file(#[case] len: usize) {
        let cell = (
            true,
            Kind::Formation,
            Vec::<Label>::new(),
            None::<Hex>,
            Some(len),
        );
        let bytes = bincode::serde::encode_to_vec(vec![(0_usize, cell)], bincode::config::legacy())
            .unwrap();
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("invalid.sodg");
        fs::write(&file, bytes).unwrap();
        assert!(Sodg::<1>::load(&file).is_err());
    }

    #[test]
    fn rejects_too_many_edges() {
        let mut g: Sodg<2> = Sodg::empty(1);
        g.formation(&[]);
        g.put(0, Label::Alpha(0), 0);
        g.put(0, Label::Alpha(1), 0);
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("invalid.sodg");
        g.save(&file).unwrap();
        assert!(Sodg::<1>::load(&file).is_err());
    }

    #[rstest]
    #[case(2)]
    #[case(usize::MAX)]
    fn rejects_cursor_outside_capacity(#[case] cursor: usize) {
        let mut g: Sodg<1> = Sodg::empty(1);
        g.next_c = cursor;
        rejects_graph(&g);
    }

    #[test]
    fn rejects_cursor_before_made_cell() {
        let mut g: Sodg<1> = Sodg::empty(1);
        g.formation(&[]);
        g.next_c = 0;
        rejects_graph(&g);
    }

    #[test]
    fn rejects_edge_outside_capacity() {
        let mut g: Sodg<1> = Sodg::empty(1);
        g.formation(&[]);
        g.put(0, Label::Alpha(0), usize::MAX);
        rejects_graph(&g);
    }

    #[test]
    fn rejects_oversized_inline_data() {
        let mut g: Sodg<1> = Sodg::empty(1);
        g.formation(&[]);
        g.cells.get_mut(0).unwrap().data = Some(Hex::Bytes([0; crate::HEX_SIZE], 9));
        rejects_graph(&g);
    }

    #[rstest]
    #[case(0)]
    #[case(1)]
    #[case(2)]
    #[case(3)]
    fn rejects_non_utf8_labels(#[case] location: usize) {
        let mut g: Sodg<1> = Sodg::empty(1);
        g.formation(&[]);
        let invalid = Label::Str([0xFF; crate::LABEL_SIZE]);
        let cell = g.cells.get_mut(0).unwrap();
        match location {
            0 => cell.attrs.push(invalid),
            1 => cell.kind = crate::Kind::Dispatch(invalid),
            2 => cell.kind = crate::Kind::Application(invalid),
            _ => {
                cell.edges.insert(invalid, 0);
            }
        }
        rejects_graph(&g);
    }

    fn rejects_graph<const N: usize>(g: &Sodg<N>) {
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("invalid.sodg");
        g.save(&file).unwrap();
        assert!(Sodg::<N>::load(&file).is_err());
    }

    #[test]
    fn rejects_duplicate_edge_labels() {
        #[derive(serde::Serialize)]
        struct WireCell {
            made: bool,
            kind: Kind,
            attrs: Vec<Label>,
            data: Option<Hex>,
            lambda: Option<String>,
            edges: Vec<(Label, usize)>,
        }
        let cell = WireCell {
            made: true,
            kind: Kind::Formation,
            attrs: vec![],
            data: None,
            lambda: None,
            edges: vec![(Label::Alpha(0), 0), (Label::Alpha(0), 0)],
        };
        let bytes = bincode::serde::encode_to_vec(
            &(vec![(0_usize, cell)], 1_usize),
            bincode::config::legacy(),
        )
        .unwrap();
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("duplicate.sodg");
        fs::write(&file, bytes).unwrap();
        assert!(Sodg::<2>::load(&file).is_err());
    }

    #[test]
    fn accepts_reordered_cell_entries() {
        let mut g: Sodg<1> = Sodg::empty(2);
        g.formation(&[]);
        let mut entries: Vec<_> = g.cells.iter().collect();
        entries.reverse();
        let bytes =
            bincode::serde::encode_to_vec(&(entries, g.next_c), bincode::config::legacy()).unwrap();
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("reordered.sodg");
        fs::write(&file, bytes).unwrap();
        let mut after = Sodg::<1>::load(&file).unwrap();
        assert_eq!(vec![0], after.keys());
        assert_eq!(1, after.formation(&[]));
    }

    #[rstest]
    #[case(0, 0)]
    #[case(2, 0)]
    #[case(2, 2)]
    fn keeps_empty_and_full_graphs(#[case] capacity: usize, #[case] made: usize) {
        let mut g: Sodg<0> = Sodg::empty(capacity);
        for _ in 0..made {
            g.formation(&[]);
        }
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("graph.sodg");
        g.save(&file).unwrap();
        let after = Sodg::<0>::load(&file).unwrap();
        assert_eq!(g.keys(), after.keys());
        assert_eq!(capacity, after.cells.capacity());
        assert_eq!(g.next_c, after.next_c);
    }

    #[test]
    fn keeps_sparse_made_cells_and_edges_to_void_cells() {
        let mut g: Sodg<1> = Sodg::empty(4);
        for _ in 0..3 {
            g.formation(&[]);
        }
        g.put(2, Label::Alpha(0), 3);
        let mut g = g.slice(2).unwrap();
        g.shrink(3);
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("sparse.sodg");
        g.save(&file).unwrap();
        let after = Sodg::<1>::load(&file).unwrap();
        assert_eq!(g.keys(), after.keys());
        assert_eq!(Some(3), after.kid(2, Label::Alpha(0)));
    }

    #[test]
    fn keeps_cursor_after_load() {
        let mut g: Sodg<1> = Sodg::empty(100);
        assert_eq!(0, g.formation(&[]));
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        g.save(file.as_path()).unwrap();
        let mut after: Sodg<1> = Sodg::load(file.as_path()).unwrap();
        assert_eq!(1, after.formation(&[]));
    }

    #[test]
    fn saves_and_loads() {
        let mut g: Sodg<1> = Sodg::empty(100);
        g.formation(&[]);
        g.delta(0, &Hex::from_str_bytes("hello"));
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        g.save(file.as_path()).unwrap();
        let after: Sodg<1> = Sodg::load(file.as_path()).unwrap();
        assert_eq!(g.inspect(0).unwrap(), after.inspect(0).unwrap());
    }
}
