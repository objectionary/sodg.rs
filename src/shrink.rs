// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use crate::{Kind, Sodg};

impl<const N: usize> Sodg<N> {
    /// Drop the cell `c` and all cells after it, as if they were never
    /// made: their kinds, attributes, Δ- and λ-assets, and edges are gone,
    /// and the next cell made gets the ID `c` again.
    ///
    /// The cells before `c` stay as they are, together with their edges,
    /// even with those pointing to the dropped cells, so it is up to
    /// the user to make sure there are no such edges.
    ///
    /// ```
    /// use sodg::{Kind, Label, Sodg};
    /// let mut g: Sodg<16> = Sodg::empty(256);
    /// let a = g.formation(&[Label::Alpha(0)]);
    /// let b = g.formation(&[]);
    /// g.put(b, Label::Alpha(0), a);
    /// g.shrink(b);
    /// assert_eq!(1, g.len());
    /// assert_eq!(Kind::Void, g.kind(b));
    /// assert_eq!(b, g.formation(&[]));
    /// ```
    pub fn shrink(&mut self, c: usize) {
        for v in c..self.next_c {
            if let Some(cell) = self.cells.get_mut(v) {
                if !cell.made {
                    continue;
                }
                cell.made = false;
                cell.kind = Kind::Void;
                cell.attrs.clear();
                cell.data = None;
                cell.lambda = None;
                cell.edges.clear();
            }
        }
        if c < self.next_c {
            self.next_c = c;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::str::FromStr as _;

    use tempfile::TempDir;

    use crate::{Hex, Kind, Label, Sodg};

    #[test]
    fn drops_cells_after_the_given_one() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let cells: Vec<usize> = (0..5).map(|_| g.formation(&[])).collect();
        g.shrink(cells[2]);
        assert_eq!(vec![cells[0], cells[1]], g.keys());
        assert_eq!(Kind::Void, g.kind(cells[4]));
    }

    #[test]
    fn keeps_cells_before_the_given_one() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let x = Label::from_str("x").unwrap();
        let parent = g.formation(&[x]);
        let kid = g.formation(&[]);
        g.put(parent, x, kid);
        g.delta(parent, &Hex::from(42_i64));
        let last = g.formation(&[]);
        g.shrink(last);
        assert_eq!(Some(kid), g.kid(parent, x));
        assert_eq!(42, g.data(parent).unwrap().to_i64().unwrap());
        assert_eq!(Kind::Formation, g.kind(kid));
    }

    #[test]
    fn makes_a_dropped_cell_again_from_scratch() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let x = Label::from_str("x").unwrap();
        let a = g.formation(&[]);
        let b = g.formation(&[x]);
        g.put(b, x, a);
        g.delta(b, &Hex::from(42_i64));
        g.lambda(b, "L_foo");
        g.shrink(b);
        assert_eq!(b, g.formation(&[]));
        assert_eq!(0, g.kids(b).count());
        assert_eq!(g.attrs(b), []);
        assert_eq!(None, g.data(b));
        assert_eq!(None, g.atom(b));
    }

    #[test]
    fn ignores_ids_after_all_cells() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let a = g.formation(&[]);
        g.shrink(100);
        assert_eq!(vec![a], g.keys());
        assert_eq!(a + 1, g.formation(&[]));
    }

    #[test]
    fn shrinks_a_loaded_graph() {
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        let mut g: Sodg<16> = Sodg::empty(256);
        let a = g.formation(&[]);
        let b = g.formation(&[]);
        g.formation(&[]);
        g.save(file.as_path()).unwrap();
        let mut after = Sodg::<16>::load(file.as_path()).unwrap();
        after.shrink(b);
        assert_eq!(vec![a], after.keys());
        assert_eq!(b, after.formation(&[]));
    }
}
