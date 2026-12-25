use crate::{Error, Figure, Result};
use std::path::Path;

#[cfg(not(target_arch = "wasm32"))]
mod native;

impl Figure {
    /// Choose the format by file extension. Render before opening the file.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        let path = path.as_ref();
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or_default();
        let data = match ext.to_ascii_lowercase().as_str() {
            "svg" => self.svg().into_bytes(),
            "html" => self.html().into_bytes(),
            #[cfg(not(target_arch = "wasm32"))]
            "png" => self.png()?,
            #[cfg(not(target_arch = "wasm32"))]
            "pdf" => self.pdf()?,
            #[cfg(target_arch = "wasm32")]
            _ => return Err(Error::Invalid("expected .svg or .html".into())),
            #[cfg(not(target_arch = "wasm32"))]
            _ => return Err(Error::Invalid("expected .svg, .html, .png or .pdf".into())),
        };
        Ok(std::fs::write(path, data)?)
    }
}
