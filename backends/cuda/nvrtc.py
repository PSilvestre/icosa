"""Compile one generated translation unit from stdin. No CUDA device required."""

import ctypes as c
import sys
from importlib.metadata import distribution


def compile_kernel(source: bytes) -> bytes:
    wheel = distribution("nvidia-cuda-nvrtc-cu12")
    library = next(p for p in wheel.files if p.name == "libnvrtc.so.12")
    api = c.CDLL(str(wheel.locate_file(library)))
    api.nvrtcGetErrorString.restype = c.c_char_p
    program = c.c_void_p()

    def check(code: int) -> None:
        if code:
            raise RuntimeError(api.nvrtcGetErrorString(code).decode())

    def read(kind: str) -> bytes:
        size = c.c_size_t()
        check(getattr(api, f"nvrtcGet{kind}Size")(program, c.byref(size)))
        buf = c.create_string_buffer(size.value)
        check(getattr(api, f"nvrtcGet{kind}")(program, buf))
        return buf.value

    check(api.nvrtcCreateProgram(c.byref(program), source, b"icosa.cu", 0, None, None))
    try:
        options = (c.c_char_p * 1)(b"--gpu-architecture=compute_80")
        code = api.nvrtcCompileProgram(program, len(options), options)
        if code:
            print(read("ProgramLog").decode(), file=sys.stderr)
            check(code)
        return read("PTX")
    finally:
        check(api.nvrtcDestroyProgram(c.byref(program)))


if __name__ == "__main__":
    ptx = compile_kernel(sys.stdin.buffer.read())
    if b".entry icosa_step(" not in ptx:
        sys.exit("missing kernel entry")
    print(f"NVRTC compiled icosa_step ({len(ptx)} PTX bytes)")
