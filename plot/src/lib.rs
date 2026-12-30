//! Offline, linked diagrams of finite Icosa objects.
//!
//! [`Figure::stack`] links equal points across panels. [`Figure::sweep`] adds
//! a slider to the HTML export. Static formats show the first sample.
//!
//! ```
//! use icosa::{Set, Relation, Values};
//! use icosa_plot::{domain, relation, Figure};
//!
//! let cells: Set = "{ A[i] : 0 <= i < 6 }".parse()?;
//! let tile: Relation = "{ A[i] -> Tile[floor(i/3), i%3] }".parse()?;
//! let params = Values::new();
//! let view = Figure::stack(vec![
//!     domain(&cells, &params, 128)?,
//!     relation(&tile, Some(&cells), &params, 128)?,
//! ])?;
//! assert!(view.svg().contains("Tile"));
//! # Ok::<(), icosa_plot::Error>(())
//! ```

#[cfg(doctest)]
#[doc = include_str!("../../docs/plotting.md")]
mod guide {}

mod algebra;
mod charts;
mod draw;
mod export;
mod interactive;
mod timeline;

pub use algebra::{arrows, demand, domain, relation};
pub use charts::{curve, tradeoffs};
pub use timeline::{conflict, dependences, diagnostic, memory, plan, problem};

use icosa::Int;

#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error(transparent)]
    Engine(#[from] icosa::Error),
    #[error(transparent)]
    Memory(#[from] icosa_planning::memory::Error),
    #[error("{0}")]
    Invalid(String),
    #[error(transparent)]
    Io(#[from] std::io::Error),
    #[error("could not render figure: {0}")]
    Export(String),
}

pub type Result<T> = std::result::Result<T, Error>;

fn check_limit(limit: usize) -> Result<()> {
    if !(1..=512).contains(&limit) {
        return Err(Error::Invalid("plot limit must be between 1 and 512".into()));
    }
    Ok(())
}

const MAX_BYTES: usize = 8 * 1024 * 1024;

fn check_size(bytes: usize) -> Result<()> {
    if bytes > MAX_BYTES {
        return Err(Error::Invalid("plot exceeds 8 MiB of drawing data".into()));
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct Frame {
    body: String,
    height: u32,
    caption: String,
    /// The part to show when this frame is the whole figure.
    alone: Option<[u32; 4]>,
}

/// A self-contained diagram. Frames retain no solver state or callbacks.
#[derive(Clone, Debug)]
pub struct Figure {
    frames: Vec<Frame>,
}

impl Figure {
    /// Stack static views, preserving shared point identities in HTML.
    pub fn stack(views: Vec<Self>) -> Result<Self> {
        Self::try_stack(views.into_iter().map(Ok))
    }

    /// Build a stack incrementally, stopping on the first limit or solver error.
    pub fn try_stack(views: impl IntoIterator<Item = Result<Self>>) -> Result<Self> {
        use std::fmt::Write;
        let mut height = 0;
        let mut body = String::new();
        let mut alone = None;
        for view in views {
            let frame = view?.single()?;
            alone = frame.alone.filter(|_| height == 0);
            if height + frame.height > 32768 {
                return Err(Error::Invalid("figure exceeds 32768 pixels in height".into()));
            }
            write!(body, r#"<g transform="translate(0 {height})">{}</g>"#, frame.body).unwrap();
            check_size(body.len())?;
            height += frame.height;
        }
        if height == 0 {
            return Err(Error::Invalid("plot needs at least one view".into()));
        }
        Ok(Self { frames: vec![Frame { body, height, caption: String::new(), alone }] })
    }

    fn single(mut self) -> Result<Frame> {
        if self.frames.len() != 1 || !self.frames[0].caption.is_empty() {
            return Err(Error::Invalid("compose views before making a sweep".into()));
        }
        Ok(self.frames.pop().unwrap())
    }

    /// Show one to 64 distinct parameter values, in the order supplied.
    pub fn sweep(
        parameter: &str,
        samples: &[Int],
        mut draw: impl FnMut(&Int) -> Result<Self>,
    ) -> Result<Self> {
        if parameter.trim().is_empty() || !(1..=64).contains(&samples.len()) {
            return Err(Error::Invalid("a sweep needs a name and 1 to 64 samples".into()));
        }
        if samples.iter().collect::<std::collections::BTreeSet<_>>().len() != samples.len() {
            return Err(Error::Invalid("duplicate sweep sample".into()));
        }
        let mut frames = Vec::with_capacity(samples.len());
        let mut bytes = 0;
        for value in samples {
            let mut frame = draw(value)?.single()?;
            frame.caption = format!("{parameter} = {value}");
            bytes += frame.body.len() + frame.caption.len();
            check_size(bytes)?;
            frames.push(frame);
        }
        Ok(Self { frames })
    }

    /// Height in SVG pixels of the tallest frame.
    pub fn height(&self) -> u32 {
        self.frames.iter().map(Frame::full_height).max().unwrap_or_default()
    }

    /// Standalone SVG, without scripts or external resources.
    pub fn svg(&self) -> String {
        self.frames[0].svg()
    }
}
