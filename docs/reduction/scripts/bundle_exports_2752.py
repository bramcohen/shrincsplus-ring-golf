"""Check the three lost bundle E exports and compare the two stream repairs."""
import re
import subprocess

BASE = "1aac672a7dab871296b68ac87e17e75f8b93ef83"
PLAIN = "a6ea060f13b49bf9780e7dedaf77081de86e1f19"
FOLD = "dcd6ce24707c7e3dc0bff35bec4e4b369d4d752c"
WEIGHTS = "7c4894aebcf02e050b45a4234ac74daffb0334c8"
OLD = "f6d2af6c253effa4c181f88d2f9bb39cc883db55"
PREFIX = "Uniform2754ChainWarmProofTraceStream"
CALLERS = ("LightSweep11to17", "ReplayQ18", "ReplayQ19")


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def source(pin, mod):
    return git("show", f"{pin}:src/{mod}.lean")


def restore():
    for name, mod, caller, predecessor, count in (
        ("finalWQ_eq", "HeavyFinalWeights2752", "HeavyFinalDate2752", WEIGHTS+"^", 1),
        ("mapPairs_card_le", "SignLogCapNondraw2752", "SignLogUpperRoot2752", OLD, 2),
    ):
        original = source(predecessor, mod)
        start = original.index("theorem "+name+" ")
        theorem = original[start:].split("\n\n")[0]
        assert name not in source(BASE, mod)
        assert source(PLAIN, mod).count(theorem) == 1
        assert source(BASE, caller) == source(PLAIN, caller)
        assert source(BASE, caller).count(name) == count
        print(name, "restored verbatim, uses", count)
    assert "\ndef mapPairs " in source(PLAIN, "SignLogCapNondraw2752")


def consumers():
    uses = set()
    for suffix in CALLERS:
        mod = "Uniform2754ChainRadiusProofJointShift"+suffix
        text = source(BASE, mod)
        assert text == source(PLAIN, mod) == source(FOLD, mod)
        rows = re.findall(r"fromSaved (Stream\d+Q\d+)\.h(\d) \1\.fineAt\2", text)
        assert len(rows) == text.count(".fineAt")
        assert not uses.intersection(rows)
        uses.update(rows)
        print(suffix, len(rows))
    assert len(uses) == 162
    return uses


def streams(pin, uses):
    paths = git("diff", "--name-only", pin+"^", pin).splitlines()
    proofs = {}
    initial = set()
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        def blob(rev, path):
            proc.stdin.write(f"{rev}:{path}\n".encode())
            proc.stdin.flush()
            _, kind, size = proc.stdout.readline().split()
            assert kind == b"blob"
            text = proc.stdout.read(int(size)).decode()
            assert proc.stdout.read(1) == b"\n"
            return text

        for path in paths:
            assert path.startswith("src/"+PREFIX)
            old, new = blob(pin+"^", path), blob(pin, path)
            ns, = re.findall(r"^namespace WarmCore.Intake.Light.Stream\.(Stream\d+Q\d+)$", new, re.M)
            assert "theorem fineAt" not in old
            reverse = new.replace("\ntheorem h0 :", "\nprivate theorem h0 :")
            if "private theorem h0 :" in old:
                assert ns not in initial and "private theorem h0 :" not in new
                initial.add(ns)
            for k in "012345":
                claim = (f"theorem fineAt{k} : (List.range (s.q + 1)).map\n"
                         f"    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w{k}) s.q) "
                         f"= k{k} := by decide +kernel\n")
                if claim not in new:
                    continue
                assert (ns, k) not in proofs
                step = new.split(claim)[1].splitlines()[0]
                assert f":= mkH s {k} w{k} c{k} d{k} k{k} l{k} " in step
                assert step.endswith(f" h{k} fineAt{k}")
                proofs[ns, k] = claim + step
                reverse = reverse.replace(claim+step, step.removesuffix(f" fineAt{k}"))
            assert reverse == old, path
        proc.stdin.close()
    assert proc.returncode == 0
    assert proofs.keys() == uses
    assert initial == {ns for ns, k in uses if k == "0"}
    print(pin[:10], "modules", len(paths), "initial", len(initial), "steps", len(proofs))
    return proofs


restore()
needed = consumers()
plain = streams(PLAIN, needed)
folded = streams(FOLD, needed)
assert plain == folded
print("same named proofs and applications")
