//! `canon explain CODE` pages and `canon guide TOPIC` subguides.

#[path = "codes.rs"]
mod codes;
pub use codes::CODES;

/// The page for an error code, or None.
pub fn explain(code: &str) -> Option<String> {
  let &(_, title, what, example, fix) = CODES.iter().find(|c| c.0 == code)?;
  let mut s = format!("{code}: {title}\n\n{what}\n");
  if let Some(ex) = example {
    let lines: Vec<String> = ex.split('\n').map(|l| format!("    {l}")).collect();
    s += &format!("\nExample:\n\n{}\n", lines.join("\n"));
  }
  if let Some(fix) = fix {
    s += &format!("\nFix: {fix}\n");
  }
  Some(s)
}

/// The subguides, one Markdown page per topic.
pub const GUIDES: &[(&str, &str)] = &[
  ("io", include_str!("../../guides/io.md")),
  ("arrays", include_str!("../../guides/arrays.md")),
  ("par", include_str!("../../guides/par.md")),
  ("ints", include_str!("../../guides/ints.md")),
  ("base", include_str!("../../guides/base.md")),
];

pub fn guide(topic: &str) -> Option<&'static str> { GUIDES.iter().find(|g| g.0 == topic).map(|g| g.1) }
