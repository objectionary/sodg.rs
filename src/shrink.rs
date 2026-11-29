// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use crate::{Kind, Sodg};

impl<const N: usize> Sodg<N> {
    /// Drop the cell `c` and all cells after it, as if they were never
    /// made: their kinds, attributes, Δ- and λ-assets, and edges are gone,
    /// and their IDs may be used for new cells.
    ///
    /// The cells before `c` stay as they are, together with their edges,
    /// even with those pointing to the dropped cells, so it is up to
    /// the user to make sure there are no such edges.
    ///
    /// ```
    /// use sodg::{Kind, Label, Sodg};
    /// let mut g: Sodg<16> = Sodg::empty(256);
    /// g.formation(0, &[Label::Alpha(0)]);
    /// g.formation(1, &[]);
    /// g.put(1, Label::Alpha(0), 0);
    /// g.shrink(1);
    /// assert_eq!(1, g.len());
    /// assert_eq!(Kind::Void, g.kind(1));
    /// ```
    pub fn shrink(&mut self, c: usize) {
        for v in c..self.top {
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
        if c < self.top {
            self.top = c;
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
        for c in 0..5 {
            g.formation(c, &[]);
        }
        g.shrink(2);
        assert_eq!(vec![0, 1], g.keys());
        assert_eq!(Kind::Void, g.kind(4));
    }

    #[test]
    fn keeps_cells_before_the_given_one() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let x = Label::from_str("x").unwrap();
        g.formation(0, &[x]);
        g.formation(1, &[]);
        g.put(0, x, 1);
        g.delta(0, &Hex::from(42_i64));
        g.formation(2, &[]);
        g.shrink(2);
        assert_eq!(Some(1), g.kid(0, x));
        assert_eq!(42, g.data(0).unwrap().to_i64().unwrap());
        assert_eq!(Kind::Formation, g.kind(1));
    }

    #[test]
    fn makes_a_dropped_cell_again_from_scratch() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let x = Label::from_str("x").unwrap();
        g.formation(0, &[]);
        g.formation(1, &[x]);
        g.put(1, x, 0);
        g.delta(1, &Hex::from(42_i64));
        g.lambda(1, "L_foo");
        g.shrink(1);
        g.formation(1, &[]);
        assert_eq!(0, g.kids(1).count());
        assert_eq!(g.attrs(1), []);
        assert_eq!(None, g.data(1));
        assert_eq!(None, g.atom(1));
    }

    #[test]
    fn ignores_ids_after_all_cells() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(0, &[]);
        g.shrink(100);
        g.formation(7, &[]);
        g.shrink(7);
        assert_eq!(vec![0], g.keys());
    }

    #[test]
    fn shrinks_a_loaded_graph() {
        let tmp = TempDir::new().unwrap();
        let file = tmp.path().join("foo.sodg");
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(0, &[]);
        g.formation(1, &[]);
        g.formation(2, &[]);
        g.save(file.as_path()).unwrap();
        let mut after = Sodg::<16>::load(file.as_path()).unwrap();
        after.shrink(1);
        assert_eq!(vec![0], after.keys());
    }
}
