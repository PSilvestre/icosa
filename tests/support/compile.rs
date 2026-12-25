//! Compile and run generated Rust programs.
use std::path::{Path, PathBuf};
use std::{error::Error, fs, process::Command};

/// Write `source` to `generated-{tag}.rs` in Cargo's test directory and compile it there without
/// warnings.
pub(crate) fn compile(tag: &str, source: &str) -> Result<PathBuf, Box<dyn Error>> {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("generated-{tag}"));
    fs::write(path.with_extension("rs"), source)?;
    let built = Command::new("rustc")
        .args(["--edition=2024", "-Dwarnings"])
        .arg(path.with_extension("rs"))
        .arg("-o")
        .arg(&path)
        .output()?;
    assert!(built.status.success(), "{tag}: {}", String::from_utf8_lossy(&built.stderr));
    Ok(path)
}

/// Run a compiled program to success and return its standard output.
pub(crate) fn run(program: &Path, args: &[&str]) -> Result<String, Box<dyn Error>> {
    let output = Command::new(program).args(args).output()?;
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{} {args:?}: {errors}", program.display());
    Ok(String::from_utf8(output.stdout)?)
}
