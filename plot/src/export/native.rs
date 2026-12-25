use crate::{Error, Figure, Result};
use resvg::{tiny_skia, usvg};
use std::sync::{Arc, LazyLock};
use svg2pdf::{ConversionOptions, PageOptions};
use usvg::fontdb::{Database, Family, Query};

static FONTS: LazyLock<Arc<Database>> = LazyLock::new(|| {
    let mut db = Database::new();
    db.load_system_fonts();
    for family in ["DejaVu Sans", "Liberation Sans", "Arial", "Noto Sans"] {
        if db.query(&Query { families: &[Family::Name(family)], ..Query::default() }).is_some() {
            db.set_sans_serif_family(family);
            break;
        }
    }
    Arc::new(db)
});

impl Figure {
    fn tree(&self) -> Result<usvg::Tree> {
        if FONTS.query(&Query { families: &[Family::SansSerif], ..Query::default() }).is_none() {
            return Err(Error::Export("install a sans-serif font such as DejaVu Sans".into()));
        }
        let options = usvg::Options { fontdb: Arc::clone(&FONTS), ..usvg::Options::default() };
        usvg::Tree::from_str(&self.svg(), &options).map_err(|e| Error::Export(e.to_string()))
    }

    /// Rasterize at the SVG's native size using installed fonts.
    pub fn png(&self) -> Result<Vec<u8>> {
        let tree = self.tree()?;
        let size = tree.size().to_int_size();
        if u64::from(size.width()) * u64::from(size.height()) > 16_000_000 {
            return Err(Error::Export("PNG exceeds 16 megapixels".into()));
        }
        let mut pixels = tiny_skia::Pixmap::new(size.width(), size.height())
            .ok_or_else(|| Error::Export("invalid PNG size".into()))?;
        resvg::render(&tree, tiny_skia::Transform::identity(), &mut pixels.as_mut());
        pixels.encode_png().map_err(|e| Error::Export(e.to_string()))
    }

    /// A single vector page with embedded fonts.
    pub fn pdf(&self) -> Result<Vec<u8>> {
        svg2pdf::to_pdf(&self.tree()?, ConversionOptions::default(), PageOptions::default())
            .map_err(|e| Error::Export(e.to_string()))
    }
}
