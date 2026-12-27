"""Exercise the PC continuity assertion in the reset-to-retirement SoC harness."""
from pathlib import Path
import re
import subprocess

out = Path("build/huma-return-soc")
for offset in (60, 62):
    word = f"{(offset << 20) | 0x8067:08x}"
    run = subprocess.run(
        [str(out / "obj/VHumaReturnSoc"), "+verilator+error+limit+100",
         "+first=800000b7", "+second=" + word, "+line_test", "+slot1_prefix"],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30)
    (out / f"line_{word}.log").write_text(run.stdout)
    pcs = re.findall(r"pc=(\w+) x=00000013 excp=0 irq=0", run.stdout)
    errors = re.findall(r"%Error: ([^:]+:\d+):", run.stdout)
    expected = [] if offset == 60 else ["huma_pc.svh:50"]
    print("line", offset, "PCs", pcs, "errors", errors)
    if (run.returncode or pcs[:2] != [f"{0x80000000+offset:08x}", "80000040"]
            or errors != expected or run.stdout.count("%Error:") != len(expected)):
        raise AssertionError(run.stdout)

# The second dependent DIVU holds retirement until the next line is available.
# Move the pair earlier by one word per test to exercise slots 1 through 7.
for gap in range(7):
    for end in (60, 62):
        offset = end - 4 * (gap + 1)
        word = f"{(offset << 20) | 0x8067:08x}"
        run = subprocess.run(
            [str(out / "obj/VHumaReturnSoc"), "+verilator+error+limit+100",
             "+first=800000b7", "+second=" + word, "+line_test", "+slot1_prefix",
             "+div_count=2", f"+gap={gap}"], text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=30)
        (out / f"adjacent_{gap}_{end}.log").write_text(run.stdout)
        expected = [] if end == 60 else ["huma_pc.svh:53"]
        errors = re.findall(r"%Error: ([^:]+:\d+):", run.stdout)
        crossing = (f"crossing slot={gap+1} prev={0x80000000+end:08x} "
                    f"expected={0x80000004+end:08x} actual=80000040")
        print(crossing, errors)
        if (run.returncode or run.stdout.count(crossing) != 1 or errors != expected
                or run.stdout.count("%Error:") != len(expected)):
            raise AssertionError(run.stdout)
