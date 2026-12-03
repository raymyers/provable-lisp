//! A monotonic clock for timing debug output: `std::time::Instant` natively,
//! and the page's `performance.now()` in the browser build (where
//! `std::time::Instant::now` panics).

use std::time::Duration;

#[cfg(not(target_arch = "wasm32"))]
#[derive(Clone, Copy)]
pub struct Instant(std::time::Instant);

#[cfg(not(target_arch = "wasm32"))]
impl Instant {
  pub fn now() -> Self { Instant(std::time::Instant::now()) }
  pub fn elapsed(&self) -> Duration { self.0.elapsed() }
}

#[cfg(target_arch = "wasm32")]
#[derive(Clone, Copy)]
pub struct Instant(f64);

#[cfg(target_arch = "wasm32")]
impl Instant {
  pub fn now() -> Self { Instant(crate::web::now_ms()) }
  pub fn elapsed(&self) -> Duration { Duration::from_secs_f64(((crate::web::now_ms() - self.0) / 1000.0).max(0.0)) }
}

impl std::fmt::Debug for Instant {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Instant") }
}
