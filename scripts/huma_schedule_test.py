import contextlib
import importlib.util
import io
import os
from pathlib import Path
import tempfile
from unittest import TestCase, main
from unittest.mock import patch

import huma_schedule as schedule


class ScheduleTest(TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        self.check = self.folder / "check"
        self.check.mkdir()
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(self.check)

    def test_priority(self):
        a = self.folder / "old.log"
        a.write_text("validation/s.log checked 1 libraries in 7.00s\n"
                     "validation/f.log checked 2 libraries in 6.90s\n")
        os.utime(a, (1, 1))
        (self.folder / "new.log").write_text(
            "validation/s.log reused 1 checked libraries\n"
            "validation/f.log checked 2 libraries in 1.03s\n"
            "validation/bad.log checked 1 libraries in 5000.0\n")
        Path(".large.aux").write_text('0 0 vo_compile_time "20.0"\n')
        history = schedule.replay_times(self.folder)
        self.assertEqual(history, {"s": 7, "f": 1.03})
        items = dict(f=[], m=[], n=[], s=[], b=["large.vo"])
        self.assertEqual(schedule.ordered(items, history), ["b", "s", "f", "m", "n"])
        self.assertEqual(schedule.ordered({}, {}), [])

    def test_real_validator(self):
        names = ["HumaDutUniqueTest", "HumaDutSimpleTest", "CheckerTest"]
        Path("proof").mkdir()
        files = ["proof/" + name + ".v" for name in names]
        for source in files:
            Path(source).write_text(source)
            Path(source + "o").write_text(source + "o")
        Path("_CoqProject.full").write_text("-Q proof Huma\n" + "\n".join(files))
        Path(".Makefile.full.d").write_text("".join(f"{f}o: {f}\n" for f in files))
        (self.folder / "test.log").write_text("validation/native.log checked 1 libraries in 90.00s\n")
        script = Path(__file__).resolve().with_name("huma_validate.py")
        spec = importlib.util.spec_from_file_location("test_validator", script)
        real = importlib.util.module_from_spec(spec)
        # No proof tools are invoked. The fixture exercises the validator's
        # real grouping, hash checks, report parser and cache handling.
        calls = []

        def fake_command(argv, stdout, stderr):
            calls.append(argv)
            for target in argv:
                if target.endswith(".vo"):
                    print(f"[intern {target} ...", file=stdout)
                    print("Checking library: Huma." + Path(target).stem, file=stdout)
            print("Modules were successfully checked", file=stdout)
            return 0

        with patch("shutil.which", return_value=str(script)), \
             patch("subprocess.call", side_effect=fake_command), \
             patch.dict(os.environ, JOBS="1", HUMA_INCREMENTAL="0"):
            spec.loader.exec_module(real)
            expected = {k: real.command(k) for k in real.groups}
            with contextlib.redirect_stdout(io.StringIO()) as output:
                real.main()
            initial = {p: p.read_bytes() for p in Path("validation").iterdir()}
            self.assertNotEqual(calls[0], expected["native"])
            calls.clear()
            with contextlib.redirect_stdout(io.StringIO()) as cold:
                schedule.run(real)
            self.assertEqual(calls[0], expected["native"])
            self.assertCountEqual(calls, expected.values())
            self.assertEqual(output.getvalue().splitlines()[-1], cold.getvalue().splitlines()[-1])
            self.assertEqual(initial, {p: p.read_bytes() for p in Path("validation").iterdir()})
            calls.clear()
            with patch.dict(os.environ, HUMA_INCREMENTAL="1"), contextlib.redirect_stdout(io.StringIO()) as warm:
                schedule.run(real)
            self.assertEqual(calls, [])
            self.assertEqual(warm.getvalue().count("reused"), 3)
            with patch("subprocess.call", return_value=1), self.assertRaises(RuntimeError):
                schedule.run(real)


if __name__ == "__main__":
    main()
