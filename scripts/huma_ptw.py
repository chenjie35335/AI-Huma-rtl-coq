"""Specialize the RV32 PTW classifier and emit its native VerilRocq model."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import pyslang

os.chdir(Path(__file__).resolve().parents[1])
rtl = Path("build/rv32/rtl")
build = Path("build/ptw")
build.mkdir(parents=True, exist_ok=True)
files = [rtl / f for f in ("common/ttg_cfg_pkg.sv", "memsys/memcpu_pkg/memcpu_pkg.sv",
                           "memsys/ptw_walk/ptw_walk_pte.sv")]
comp = pyslang.ast.Compilation()
for path in files:
    comp.addSyntaxTree(pyslang.syntax.SyntaxTree.fromFile(str(path)))
(top,) = comp.getRoot().topInstances
assert top.name == "ptw_walk_pte" and not any(d.isError() for d in comp.getAllDiagnostics())
sv = files[-1].read_text().replace("import memcpu_pkg::*; import ttg_cfg_pkg::*; ", "")
for key, expected in dict(XLEN_BITS=32, PT_LEVELS=2, PT_LVL_W=1, PT_VPN_PART_W=10,
                          PT_PPN_W=20, PT_PERM_W=8).items():
    value = int(top.body.lookupName(key).value.value)
    assert value == expected, (key, value)
    sv = re.sub(r"\b" + key + r"\b", str(value), sv)
(build / "gold.sv").write_text(sv)
# Compress ten procedural tests. Check every output for all 33 input bits
# before invoking VerilRocq on the shorter equivalent module.
folded, count = re.subn(r"  logic misaligned;.*?\n  end\n",
                        "  wire misaligned = level && (pte_w[19:10] != 10'd0);\n",
                        sv, flags=re.S)
assert count == 1
(build / "folded.sv").write_text(folded)
miter = ("read_verilog -sv gold.sv; rename ptw_walk_pte gold; "
         "read_verilog -sv folded.sv; proc; opt; "
         "miter -equiv -flatten gold ptw_walk_pte check; "
         "sat -verify -prove trigger 0 check")
if "YOSYS" in os.environ or shutil.which("yosys"):
    command = [os.getenv("YOSYS", "yosys"), "-Q", "-q", "-p", miter]
else:
    # The same Yosys passes are available in the joined SoC's Python toolchain.
    command = [sys.executable, "-c",
               "import sys; from pyosys import libyosys as y; y.run_pass(sys.argv[1], y.Design())",
               miter]
subprocess.run(command, cwd=build, check=True)
lab = Path(os.getenv("VERILROCQ_LAB", "../verilrocq-lab"))


def emit(input_sv, module, directory, subpath=""):
    subprocess.run([sys.executable, lab / "generation/generate.py", "--input", input_sv,
                    "--top", module, "--out", directory, "--emit-rocq"], check=True)
    dest = Path("verification/ptw") / subpath
    dest.mkdir(parents=True, exist_ok=True)
    package = "HumaPtw" + ("." + subpath if subpath else "")
    for name in ["CircuitNotation.v", "Circuit.v", "Verification.v"]:
        text = (directory / "rocq" / name).read_text()
        # Avoid a generated binder shadowing the PTE execute signal x.
        text = text.replace("vid_of_code (x : positive) : option vid := match x",
                            "vid_of_code (vid_key : positive) : option vid := match vid_key")
        text = text.replace("Require Export ", f"From {package} Require Export ")
        (dest / name).write_text(text)


emit(build / "folded.sv", top.name, build)
# Extract the same permission function used by both the TLB hit and
# PTW response paths. Keep its argument list and procedural assignments.
pkg = (rtl / "backend/tlb_mmu/tlb_mmu_pkg.sv").read_text()
func = pkg.split("function automatic logic perm_ok(")[1].split("endfunction")[0]
for key, value in re.findall(r"localparam (?:int|logic \[1:0\]) ((?:PERM|ACC)_\w+) = (\S+);", pkg):
    func = re.sub(r"\b" + key + r"\b", value, func)
ports, logic = func.split(");", 1)
decl, body = logic.split("fail;", 1)
assert body.count("return ") == 1
access = ("module ptw_access(" + ports + ", output logic allow);" + decl + "fail;\n"
          + "  always_comb begin" + body.replace("return ", "allow = ") + "end\nendmodule\n")
(build / "access.sv").write_text(access)
emit(build / "access.sv", "ptw_access", build / "access", "Access")
