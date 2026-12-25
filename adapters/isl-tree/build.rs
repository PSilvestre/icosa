use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=isl.cpp");
    println!("cargo:rerun-if-env-changed=CXX");
    let helper = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("isl-tree");
    let status = Command::new(env::var_os("CXX").unwrap_or_else(|| "c++".into()))
        .args(["-std=c++17", "isl.cpp", "-lisl", "-o"])
        .arg(&helper)
        .status()
        .expect("C++17 compiler required for the ISL adapter");
    assert!(status.success(), "install the ISL development headers and library");
    println!("cargo:rustc-env=ISL_TREE={}", helper.display());
}
