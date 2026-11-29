// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

use anyhow::Context as _;
#[cfg(debug_assertions)]
use log::trace;

use crate::Sodg;
use crate::{Hex, Kind, Label};

impl<const N: usize> Sodg<N> {
    /// Make a new formation with the attributes `attrs`
    /// (the command `F c attr0 attr1 ...`) and return its ID.
    ///
    /// For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Kind, Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let x = Label::from_str("x").unwrap();
    /// let c = g.formation(&[x]);
    /// assert_eq!(Kind::Formation, g.kind(c));
    /// assert_eq!(&[x], g.attrs(c));
    /// ```
    ///
    /// # Panics
    ///
    /// If the graph is full.
    #[inline]
    pub fn formation(&mut self, attrs: &[Label]) -> usize {
        let c = self.make();
        let cell = self.cells.get_mut(c).unwrap();
        cell.kind = Kind::Formation;
        cell.attrs = attrs.to_vec();
        #[cfg(debug_assertions)]
        trace!("#formation: c{c} made with {} attribute(s)", attrs.len());
        c
    }

    /// Make a new dispatch of the attribute `attr` from the
    /// cell `base` (the command `D c base attr`) and return its ID.
    ///
    /// The cell gets the kind [`Kind::Dispatch`] with `attr` inside
    /// and the edge `π` to `base`. For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Kind, Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let x = Label::from_str("x").unwrap();
    /// let base = g.formation(&[x]);
    /// let c = g.dispatch(base, x);
    /// assert_eq!(Kind::Dispatch(x), g.kind(c));
    /// assert_eq!(base, g.kid(c, Label::Greek('π')).unwrap());
    /// ```
    ///
    /// # Panics
    ///
    /// If the graph is full.
    #[inline]
    pub fn dispatch(&mut self, base: usize, attr: Label) -> usize {
        let c = self.make();
        self.cells.get_mut(c).unwrap().kind = Kind::Dispatch(attr);
        self.link(c, base, Label::Greek('π'));
        #[cfg(debug_assertions)]
        trace!("#dispatch: c{c} made as c{base}.{attr}");
        c
    }

    /// Make a new application of the cell `proto` with
    /// the cell `arg` bound to the attribute `attr`
    /// (the command `A c proto attr arg`) and return its ID.
    ///
    /// The cell gets the kind [`Kind::Application`] with `attr` inside,
    /// the edge `π` to `proto`, and the edge `attr` to `arg`. For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Kind, Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let z = Label::from_str("z").unwrap();
    /// let proto = g.formation(&[z]);
    /// let arg = g.formation(&[]);
    /// let c = g.application(proto, z, arg);
    /// assert_eq!(Kind::Application(z), g.kind(c));
    /// assert_eq!(proto, g.kid(c, Label::Greek('π')).unwrap());
    /// assert_eq!(arg, g.kid(c, z).unwrap());
    /// ```
    ///
    /// # Panics
    ///
    /// If the graph is full.
    #[inline]
    pub fn application(&mut self, proto: usize, attr: Label, arg: usize) -> usize {
        let c = self.make();
        self.cells.get_mut(c).unwrap().kind = Kind::Application(attr);
        self.link(c, proto, Label::Greek('π'));
        self.link(c, arg, attr);
        #[cfg(debug_assertions)]
        trace!("#application: c{c} made as c{proto}({attr} ↦ c{arg})");
        c
    }

    /// Make a new termination `⊥` (the command `T c`) and return its ID.
    ///
    /// The cell gets the kind [`Kind::Termination`]. For example:
    ///
    /// ```
    /// use sodg::{Kind, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.termination();
    /// assert_eq!(Kind::Termination, g.kind(c));
    /// ```
    ///
    /// # Panics
    ///
    /// If the graph is full.
    #[inline]
    pub fn termination(&mut self) -> usize {
        let c = self.make();
        self.cells.get_mut(c).unwrap().kind = Kind::Termination;
        #[cfg(debug_assertions)]
        trace!("#termination: c{c} made as ⊥");
        c
    }

    /// Put the cell `kid` to the attribute `attr` of the cell `c`
    /// (the command `P c attr kid`), making an edge from `c` to `kid`.
    ///
    /// For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let x = Label::from_str("x").unwrap();
    /// let c = g.formation(&[x]);
    /// let kid = g.formation(&[]);
    /// g.put(c, x, kid);
    /// assert_eq!(kid, g.kid(c, x).unwrap());
    /// ```
    ///
    /// If the attribute already has a kid, it is replaced.
    ///
    /// # Panics
    ///
    /// If either cell is out of the capacity of the graph.
    #[inline]
    pub fn put(&mut self, c: usize, attr: Label, kid: usize) {
        self.link(c, kid, attr);
    }

    /// Set the Δ-asset of the cell `c` (the command `Δ c data`).
    ///
    /// For example:
    ///
    /// ```
    /// use sodg::{Hex, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// g.delta(c, &Hex::from(42_i64));
    /// assert_eq!(42, g.data(c).unwrap().to_i64().unwrap());
    /// ```
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[inline]
    pub fn delta(&mut self, c: usize, d: &Hex) {
        self.cells.get_mut(c).unwrap().data = Some(d.clone());
        #[cfg(debug_assertions)]
        trace!("#delta: data of c{c} set to {d}");
    }

    /// Set the λ-asset of the cell `c` (the command `λ c name`).
    ///
    /// For example:
    ///
    /// ```
    /// use sodg::Sodg;
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// g.lambda(c, "L_foo");
    /// assert_eq!(Some("L_foo"), g.atom(c));
    /// ```
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[inline]
    pub fn lambda(&mut self, c: usize, name: &str) {
        self.cells.get_mut(c).unwrap().lambda = Some(name.to_string());
        #[cfg(debug_assertions)]
        trace!("#lambda: λ-asset of c{c} set to {name}");
    }

    /// Get the kind of the cell `c`.
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[must_use]
    #[inline]
    pub fn kind(&self, c: usize) -> Kind {
        self.cells.get(c).unwrap().kind
    }

    /// Get the attributes of the formation in the cell `c`, in the order
    /// they were given to [`Sodg::formation`], including those without kids.
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[must_use]
    #[inline]
    pub fn attrs(&self, c: usize) -> &[Label] {
        &self.cells.get(c).unwrap().attrs
    }

    /// Get the name of the λ-asset of the cell `c`, if it was set
    /// by [`Sodg::lambda`].
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[must_use]
    #[inline]
    pub fn atom(&self, c: usize) -> Option<&str> {
        self.cells.get(c).unwrap().lambda.as_deref()
    }

    /// Make a new cell, right after the last one given out, and return its ID.
    ///
    /// # Panics
    ///
    /// If the graph is full.
    pub(crate) fn make(&mut self) -> usize {
        let c = self.next_c;
        self.make_at(c);
        c
    }

    /// Make the cell `c` alive, making sure no future cell gets its ID.
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    pub(crate) fn make_at(&mut self, c: usize) {
        assert!(
            c < self.cells.capacity(),
            "The graph is full, can't make c{c}"
        );
        self.cells.get_mut(c).unwrap().made = true;
        if c >= self.next_c {
            self.next_c = c + 1;
        }
    }

    /// Make an edge from the cell `c1` to the cell `c2` and put
    /// the label `a` on it, replacing the edge with the same label, if any.
    pub(crate) fn link(&mut self, c1: usize, c2: usize, a: Label) {
        self.cells.get_mut(c1).unwrap().edges.insert(a, c2);
        #[cfg(debug_assertions)]
        trace!("#link: edge added c{c1}.{a} → c{c2}");
    }

    /// Read the Δ-asset of the cell `c`.
    ///
    /// Reading doesn't change the graph, so the same data
    /// may be read any number of times:
    ///
    /// ```
    /// use sodg::Hex;
    /// use sodg::Sodg;
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// let data = Hex::from_str_bytes("hello, world!");
    /// g.delta(c, &data);
    /// assert_eq!(data, g.data(c).unwrap());
    /// assert_eq!(data, g.data(c).unwrap());
    /// ```
    ///
    /// If there is no data, `None` will be returned, for example:
    ///
    /// ```
    /// use sodg::Sodg;
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// assert!(g.data(c).is_none());
    /// ```
    ///
    /// # Panics
    ///
    /// If the cell `c` is out of the capacity of the graph.
    #[must_use]
    #[inline]
    pub fn data(&self, c: usize) -> Option<Hex> {
        self.cells.get(c).unwrap().data.clone()
    }

    /// Find all kids of a cell.
    ///
    /// For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// let kid = g.formation(&[]);
    /// g.put(c, Label::from_str("k").unwrap(), kid);
    /// let (a, to) = g.kids(c).next().unwrap().clone();
    /// assert_eq!("k", a.to_string());
    /// assert_eq!(kid, *to);
    /// ```
    ///
    /// Just in case, if you need to put all names into a single line:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use itertools::Itertools;
    /// use sodg::{Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// let kid = g.formation(&[]);
    /// g.put(c, Label::from_str("a").unwrap(), kid);
    /// g.put(c, Label::from_str("b").unwrap(), kid);
    /// g.put(c, Label::from_str("c").unwrap(), kid);
    /// let mut names = g.kids(c).into_iter().map(|(a, _)| a.to_string()).collect::<Vec<String>>();
    /// names.sort();
    /// assert_eq!("a,b,c", names.join(","));
    /// ```
    ///
    /// # Panics
    ///
    /// If the cell `c` is absent, `Err` will be returned.
    #[inline]
    pub fn kids(&self, c: usize) -> impl Iterator<Item = (&Label, &usize)> + '_ {
        self.cells
            .get(c)
            .with_context(|| format!("Can't find c{c} in kids()"))
            .unwrap()
            .edges
            .iter()
    }

    /// Find a kid of a cell, by its edge name, and return the ID of the cell found.
    ///
    /// For example:
    ///
    /// ```
    /// use std::str::FromStr as _;
    /// use sodg::{Label, Sodg};
    /// let mut g : Sodg<16> = Sodg::empty(256);
    /// let c = g.formation(&[]);
    /// let kid = g.formation(&[]);
    /// let k = Label::from_str("k").unwrap();
    /// g.put(c, k, kid);
    /// assert_eq!(kid, g.kid(c, k).unwrap());
    /// ```
    ///
    /// # Panics
    ///
    /// If the cell `c` is absent, it will panic.
    #[must_use]
    #[inline]
    pub fn kid(&self, c: usize, a: Label) -> Option<usize> {
        for e in &self.cells.get(c).unwrap().edges {
            if *e.0 == a {
                return Some(*e.1);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use std::str::FromStr as _;

    use super::*;

    fn label(s: &str) -> Label {
        Label::from_str(s).unwrap()
    }

    #[test]
    fn makes_simple_formation() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[Label::Alpha(0)]);
        let kid = g.formation(&[]);
        g.put(c, Label::Alpha(0), kid);
        assert_eq!(2, g.len());
        assert_eq!(Kind::Formation, g.kind(c));
    }

    #[test]
    fn keeps_void_attributes_of_formation() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[label("z"), label("t")]);
        assert_eq!(&[label("z"), label("t")], g.attrs(c));
        assert_eq!(0, g.kids(c).count());
    }

    #[test]
    fn makes_dispatch() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let base = g.formation(&[label("x")]);
        let c = g.dispatch(base, label("x"));
        assert_eq!(Kind::Dispatch(label("x")), g.kind(c));
        assert_eq!(base, g.kid(c, Label::Greek('π')).unwrap());
        assert_eq!(1, g.kids(c).count());
    }

    #[test]
    fn makes_application() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let proto = g.formation(&[label("z")]);
        let arg = g.formation(&[]);
        let c = g.application(proto, label("z"), arg);
        assert_eq!(Kind::Application(label("z")), g.kind(c));
        assert_eq!(proto, g.kid(c, Label::Greek('π')).unwrap());
        assert_eq!(arg, g.kid(c, label("z")).unwrap());
    }

    #[test]
    fn makes_termination() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.termination();
        assert_eq!(Kind::Termination, g.kind(c));
        assert_eq!(0, g.attrs(c).len());
    }

    #[test]
    fn sets_lambda() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[]);
        assert!(g.atom(c).is_none());
        g.lambda(c, "Lorg_eolang_number_plus");
        assert_eq!(Some("Lorg_eolang_number_plus"), g.atom(c));
    }

    #[test]
    fn knows_void_kind() {
        let g: Sodg<16> = Sodg::empty(256);
        assert_eq!(Kind::Void, g.kind(3));
    }

    #[test]
    fn fetches_kid() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[]);
        let kid = g.formation(&[]);
        let k = label("hello");
        g.put(c, k, kid);
        assert_eq!(kid, g.kid(c, k).unwrap());
    }

    #[test]
    fn puts_two_names() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[]);
        let kid = g.formation(&[]);
        let first = label("first");
        g.put(c, first, kid);
        let second = label("second");
        g.put(c, second, kid);
        assert_eq!(kid, g.kid(c, first).unwrap());
        assert_eq!(kid, g.kid(c, second).unwrap());
    }

    #[test]
    fn overwrites_edge() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let c = g.formation(&[]);
        let first = g.formation(&[]);
        g.put(c, label("foo"), first);
        let second = g.formation(&[]);
        g.put(c, label("foo"), second);
        assert_eq!(second, g.kid(c, label("foo")).unwrap());
    }

    #[test]
    fn puts_to_root() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        g.formation(&[]);
        g.put(0, label("x"), 1);
        assert!(g.kid(0, label("ρ")).is_none());
        assert!(g.kid(0, label("σ")).is_none());
    }

    #[test]
    fn sets_simple_data() {
        let mut g: Sodg<16> = Sodg::empty(256);
        let data = Hex::from_str_bytes("hello");
        g.formation(&[]);
        g.delta(0, &data);
        assert_eq!(data, g.data(0).unwrap());
    }

    #[test]
    fn finds_all_kids() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        g.formation(&[]);
        g.put(0, label("one"), 1);
        g.put(0, label("two"), 1);
        assert_eq!(2, g.kids(0).count());
        let mut names = vec![];
        for (a, to) in g.kids(0) {
            names.push(format!("{a}/{to}"));
        }
        names.sort();
        assert_eq!("one/1,two/1", names.join(","));
    }

    #[test]
    fn builds_list_of_kids() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        g.formation(&[]);
        g.put(0, label("one"), 1);
        g.put(0, label("two"), 1);
        g.put(0, label("three"), 1);
        let mut names: Vec<String> = g.kids(0).map(|(a, _)| format!("{a}")).collect();
        names.sort();
        assert_eq!("one,three,two", names.join(","));
    }

    #[test]
    fn gets_data_from_empty_cell() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        assert!(g.data(0).is_none());
    }

    #[test]
    fn gets_absent_kid() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[]);
        assert!(g.kid(0, label("hello")).is_none());
    }

    #[test]
    fn gets_kid_from_absent_cell() {
        let g: Sodg<16> = Sodg::empty(256);
        assert!(g.kid(0, label("hello")).is_none());
    }

    #[test]
    fn gives_new_ids_one_after_another() {
        let mut g: Sodg<16> = Sodg::empty(256);
        assert_eq!(0, g.formation(&[]));
        assert_eq!(1, g.dispatch(0, label("x")));
        assert_eq!(2, g.application(0, label("y"), 1));
        assert_eq!(3, g.termination());
        assert_eq!(4, g.len());
    }

    #[test]
    #[should_panic(expected = "The graph is full")]
    fn panics_when_graph_is_full() {
        let mut g: Sodg<16> = Sodg::empty(2);
        g.formation(&[]);
        g.formation(&[]);
        g.formation(&[]);
    }

    #[test]
    fn keeps_root_after_reading_lonely_cell() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[label("a")]);
        g.formation(&[]);
        g.put(0, label("a"), 1);
        g.formation(&[]);
        g.delta(2, &Hex::from(42_i64));
        assert_eq!(vec![0, 1, 2], g.keys());
        assert_eq!(42, g.data(2).unwrap().to_i64().unwrap());
        assert_eq!(vec![0, 1, 2], g.keys());
    }

    #[test]
    fn never_reuses_id_after_reading_data() {
        let mut g: Sodg<16> = Sodg::empty(256);
        g.formation(&[label("a")]);
        g.formation(&[label("b")]);
        g.formation(&[]);
        g.delta(2, &Hex::from(1_i64));
        g.put(0, label("a"), 1);
        g.put(1, label("b"), 2);
        assert_eq!(1, g.data(2).unwrap().to_i64().unwrap());
        assert_eq!(3, g.formation(&[]));
        assert_eq!(4, g.len());
    }
}
