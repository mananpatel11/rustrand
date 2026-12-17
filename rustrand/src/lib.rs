//! # rustrand — SystemVerilog-style constrained random verification for Rust
//!
//! ```ignore
//! rustrand::randclass! {
//!     pub struct BusTxn {
//!         pub rand  addr: u32,
//!         pub rand  len:  u8,
//!         pub randc id:   u8,
//!         pub rand  kind: u8,
//!         pub       mode_hint: u8,          // not random
//!     }
//!     constraint c_addr  { addr % 4 == 0; addr inside { [0x1000:0x1FFF], [0x8000:0x8FFF] }; }
//!     constraint c_len   { len inside {1, 2, 4, 8}; (kind == 0) -> (len == 1); }
//!     constraint c_soft  { soft len == 4; }
//!     constraint c_kind  { kind dist { 0 := 1, 1 := 3, [2:3] :/ 4 }; }
//!     constraint c_order { solve kind before len; }
//!     constraint c_id    { id < 16; }
//! }
//!
//! let mut t = BusTxn::default();
//! t.randomize()?;
//! rustrand::randomize_with!(t, |addr, len| { addr < 0x1100; len != 8; })?;
//! ```
//!
//! See `README.md` at the workspace root for the full feature list and the
//! (deliberate) differences from IEEE 1800.

pub mod bdd;
mod bitblast;
pub mod class;
pub mod domain;
pub mod expr;
mod hybrid;
pub mod problem;
mod propagate;
pub mod rng;
mod smt;
pub mod solver;

pub use class::ClassState;
pub use rustrand_macros::{randclass, randomize_with};
pub use expr::{guard_and, index, ops, sum, unique, AsExpr, BinOp, Expr, ExprList, SetItem, UnOp};
pub use problem::{DistItem, Problem};
pub use rng::{set_global_seed, Rng};
pub use hybrid::SolverCache;
pub use solver::{solve, solve_cached, Mode, RandError, Stats};
