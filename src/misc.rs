// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use itertools::Itertools as _;

use crate::Sodg;

impl<const N: usize> Sodg<N> {
    /// Get total number of cells in the graph.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys().len()
    }

    /// Is it empty?
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Get keys of all cells alive, in ascending order.
    #[must_use]
    pub fn keys(&self) -> Vec<usize> {
        self.cells
            .iter()
            .filter(|(_, cell)| cell.made)
            .map(|(v, _)| v)
            .sorted()
            .collect::<Vec<usize>>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_cells() {
        let g: Sodg<16> = Sodg::empty(256);
        assert_eq!(0, g.len());
    }

    #[test]
    fn keeps_order_of_keys_after_clone() {
        let mut g: Sodg<16> = Sodg::empty(37);
        g.formation(&[]);
        g.formation(&[]);
        assert_eq!(
            g.clone().keys(),
            g.keys(),
            "Keys of a cloned graph are not in the same order"
        );
    }
}
