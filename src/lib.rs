// SPDX-FileCopyrightText: Copyright (c) 2022-2026 Objectionary.com
// SPDX-License-Identifier: MIT

//! This is a memory structure with cells and edges between them,
//! which we call Surging Object `DiGraph` (SODG), because it expects
//! modifications coming from a user (through [`Sodg::formation`],
//! [`Sodg::dispatch`], [`Sodg::application`], [`Sodg::termination`],
//! [`Sodg::put`], [`Sodg::delta`], and [`Sodg::lambda`]). A cell, once made,
//! stays in the graph until [`Sodg::shrink`] drops it, together with all
//! cells after it, and reading its Δ-asset with [`Sodg::data`] doesn't
//! change anything.
//!
//! Every cell stands for a 𝜑-expression and has a [`Kind`]:
//!
//! - `F o attr0 attr1 ...` makes the cell `o` a formation with these
//!   attributes, see [`Sodg::formation`]. The attributes are kept in the
//!   cell, see [`Sodg::attrs`], while their values are attached later
//!   by `P`.
//! - `D o base attr` makes the cell `o` the dispatch `base.attr`,
//!   see [`Sodg::dispatch`]. The cell gets the kind [`Kind::Dispatch`]
//!   with `attr` inside and a single edge `π` pointing to `base`.
//!   The dispatch is not resolved while the graph is being built.
//! - `A o proto attr arg` makes the cell `o` the application
//!   `proto( attr ↦ arg )`, see [`Sodg::application`]. The cell gets the
//!   kind [`Kind::Application`] with `attr` inside, an edge `π` pointing
//!   to `proto`, and an edge `attr` pointing to `arg`.
//! - `T o` makes the cell `o` the termination `⊥`, see
//!   [`Sodg::termination`]. The cell gets the kind [`Kind::Termination`].
//! - `P o attr kid` puts `kid` to the attribute `attr` of `o`, making
//!   an edge `attr` from `o` to `kid`, see [`Sodg::put`].
//! - `Δ o data` sets the Δ-asset of `o`, see [`Sodg::delta`].
//! - `λ o name` sets the λ-asset of `o`, see [`Sodg::lambda`].
//!
//! For example, here is how you create a formation with a single
//! attribute `foo`, which is bound to another formation:
//!
//! ```
//! use std::str::FromStr as _;
//!
//! use sodg::{Label, Sodg};
//! let mut sodg: Sodg<16> = Sodg::empty(256);
//! let foo = Label::from_str("foo").unwrap();
//! let root = sodg.formation(&[foo]);
//! let kid = sodg.formation(&[]);
//! sodg.put(root, foo, kid);
//! assert_eq!(kid, sodg.kid(root, foo).unwrap());
//! ```

#![doc(html_root_url = "https://docs.rs/sodg/0.0.0")]
#![deny(warnings)]
#![warn(clippy::all, clippy::pedantic, clippy::nursery, clippy::cargo)]
#![allow(clippy::multiple_inherent_impl)]
#![allow(clippy::multiple_crate_versions)]

use std::collections::HashMap;

use serde::{Deserialize, Serialize};

mod clone;
mod ctors;
mod debug;
mod dot;
mod find;
mod hex;
mod inspect;
mod label;
mod merge;
mod misc;
mod ops;
mod script;
mod serialization;
mod shrink;
mod slice;
mod xml;

const HEX_SIZE: usize = 8;

/// An object-oriented representation of binary data
/// in hexadecimal format, which can be put into cells of the graph.
///
/// You can create it from Rust primitives:
///
/// ```
/// use sodg::Hex;
/// let d = Hex::from(65534);
/// assert_eq!("00-00-FF-FE", d.print());
/// ```
///
/// Then, you can turn it back to Rust primitives:
///
/// ```
/// use sodg::Hex;
/// let d = Hex::from(65534_i64);
/// assert_eq!(65534, d.to_i64().unwrap());
/// ```
#[derive(Serialize, Deserialize, Clone)]
pub enum Hex {
    Vector(Vec<u8>),
    Bytes([u8; HEX_SIZE], usize),
}

/// The maximum number of bytes in a [`Label::Str`], in UTF-8.
const LABEL_SIZE: usize = 32;

/// A label on an edge.
///
/// A [`Label::Str`] keeps up to 32 bytes of UTF-8 text, padded with zeros,
/// which is enough for long attributes of EO objects, like `as-number`:
///
/// ```
/// use std::str::FromStr;
/// use sodg::Label;
/// let l = Label::from_str("as-number").unwrap();
/// assert_eq!("as-number", l.to_string());
/// ```
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash, Clone, Copy, Serialize, Deserialize)]
pub enum Label {
    Greek(char),
    Alpha(usize),
    Str([u8; LABEL_SIZE]),
}

/// What a cell of the graph stands for.
///
/// A cell that was never made by [`Sodg::formation`], [`Sodg::dispatch`],
/// [`Sodg::application`], or [`Sodg::termination`] is [`Kind::Void`].
#[derive(PartialEq, Eq, Clone, Copy, Debug, Serialize, Deserialize)]
pub enum Kind {
    /// Nothing is known about the cell.
    Void,
    /// A formation, like `⟦ x ↦ ..., y ↦ ... ⟧`.
    Formation,
    /// A dispatch of the attribute, like `base.attr`; the base
    /// is the kid of the cell at the edge `π`.
    Dispatch(Label),
    /// An application with the attribute, like `proto( attr ↦ arg )`;
    /// the proto is the kid of the cell at the edge `π`, while the
    /// argument is the kid at the edge `attr`.
    Application(Label),
    /// A termination, like `⊥`, which a VM must fail on only
    /// when it actually reaches it.
    Termination,
}

/// A wrapper of a plain text with graph-modifying instructions,
/// as printed by `phino sodg`.
///
/// For example, you can pass the following instructions to it:
///
/// ```text
/// F η0 foo
/// F η1 x
/// F η2
/// Δ η2 2A-
/// P η1 x η2
/// λ η1 L_foo
/// P η0 foo η1
/// ```
///
/// Each line is a command: a letter and its arguments, separated
/// by spaces. The names of cells, like `η0` above, are bound to
/// the IDs of the cells made by `F`, `D`, `A`, and `T`, during the
/// deployment of this script to a [`Sodg`].
pub struct Script {
    /// The text of it.
    txt: String,
    /// The names of cells dynamically discovered.
    vars: HashMap<String, usize>,
}

/// A struct that represents a Surging Object Di-Graph (SODG).
///
/// You make cells in it, attach them one to another with edges,
/// put data into some of them, and read data back, for example:
///
/// ```
/// use sodg::{Label, Sodg};
/// let mut sodg: Sodg<16> = Sodg::empty(256);
/// let a = sodg.formation(&[Label::Alpha(0)]);
/// let b = sodg.formation(&[Label::Alpha(1)]);
/// sodg.put(a, Label::Alpha(0), b);
/// let c = sodg.formation(&[]);
/// sodg.put(b, Label::Alpha(1), c);
/// assert_eq!(1, sodg.kids(a).count());
/// assert_eq!(1, sodg.kids(b).count());
/// ```
///
/// This package is used in [reo](https://github.com/objectionary/reo)
/// project, as a memory model for objects and dependencies between them.
#[derive(Serialize, Deserialize)]
pub struct Sodg<const N: usize> {
    #[serde(deserialize_with = "serialization::deserialize_cells")]
    cells: emap::Map<Cell<N>>,
    /// The ID of the next cell to be made, which is one more than
    /// the largest ID of a made cell, so all cells are below it.
    next_c: usize,
}

#[derive(Serialize, Deserialize, Clone)]
struct Cell<const N: usize> {
    /// Whether the cell was made by [`Sodg::formation`],
    /// [`Sodg::dispatch`], or [`Sodg::application`].
    made: bool,
    kind: Kind,
    attrs: Vec<Label>,
    data: Option<Hex>,
    #[serde(deserialize_with = "serialization::deserialize_lambda")]
    lambda: Option<String>,
    #[serde(deserialize_with = "serialization::deserialize_edges")]
    edges: micromap::Map<Label, usize, N>,
}

#[cfg(test)]
#[ctor::ctor(unsafe)]
fn init() {
    use log::LevelFilter;
    use simple_logger::SimpleLogger;

    SimpleLogger::new()
        .without_timestamps()
        .with_level(LevelFilter::Trace)
        .init()
        .unwrap();
}
