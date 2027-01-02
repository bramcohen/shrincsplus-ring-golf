"""Compare independent reader adapter roots against a common RL-49 overlay."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

BASE = "fd9c27ff721fab7e5b86e1c5c6ff03b93525a128"
CERT = "27a27266fd559fc0e69faf16868556efc6853f16"
SHAKER = "36bd4347d5e29715b5da0be808942d2dd52b9f81a22a91325a344414ee9df569"
OVERLAY = {"Uniform2752Certificate" + s for s in ("Live", "OwnerWalk", "Price", "Reduced", "Walk")}
CONTROL = {
    "Uniform2752CertificateReduced": ["certificate_reduced"],
    "Images2752": ["images2752", "images2752_signature", "images2752_bytes"],
}
WINNER = {
    "ReaderRow7Suffix2752": ["remainingReaderHypotheses_of_row7_winner"],
    "Uniform2752ReaderInputs2752": ["logReaderOfInputs"],
    "Uniform2752ReaderRecord": ["fixedFactors"],
}
SHARED = {
    "Uniform2752NoncePaidBase": ["paidBase_ft", "paidBase_fs", "paidBase_fb", "paidBase_fo"],
    "Uniform2752ReaderRecord": ["fixedFactors"],
    "SignLogCompleteAssembly2752": ["scope_retained_transfer", "scope_log"],
    "Uniform2752ReaderLog": ["log_book_sub"],
    "SignLogInstalledGridMean2752": ["installed_eq"],
    "Uniform2752ReaderTags": ["lost_nn", "lost_small"],
    "Uniform2752ReaderAtoms": ["bill_mean"],
}
DIRECT = SHARED | {
    "Uniform2752ReaderPartialAssembly2752": ["rep_tags", "hu", "full"],
    "Uniform2752ReaderInputs2752": ["reader_rows", "panels_service"],
    "ReaderForwardLeaves2752": ["tagInputs2752"],
}
THIN = SHARED | {
    "ReaderMeasureRep2752": ["prepared_direct"],
    "Uniform2752ReaderPanels": ["panels_service"],
}

SHIFT = THIN | {
    "Uniform2752ReaderCoverage": ["covers"],
    "Uniform2752ReaderIncidence": ["guard"],
    "Uniform2752ReaderEmpty": ["quote_history"],
}
WITH_LENGTH = SHIFT | {"Uniform2752CoupledService": ["len_eq"]}


def load_shaker():
    # The bundle does not include the packer. replay.toml pins its Git blob.
    source = sys.stdin.buffer.read()
    if sha256(source).hexdigest() != SHAKER:
        raise ValueError("expected the pinned decl_shake.py on standard input")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "decl_shake.py"
        path.write_bytes(source)
        spec = spec_from_file_location("decl_shake", path)
        mod = module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
    return mod


def measure(d, parsed, extra):
    roots = CONTROL | extra
    keep = set()
    todo = list(roots)
    for m, names in roots.items():
        for name in names:
            assert any(name in b.names + b.full_names for b in parsed[m].blocks), (m, name)
    while todo:
        m = todo.pop()
        if m in parsed and m not in keep:
            keep.add(m)
            todo.extend(parsed[m].imports)
    # Keep the namespace and open-directive scan local to the selected graph.
    graph = {m: pm for m, pm in parsed.items() if m in keep}
    emitted = d.shake(graph, list(roots), sum(roots.values(), []))["emitted"]
    return sum(len(text.encode()) for text in emitted.values())


def main():
    d = load_shaker()
    d.set_memory_limit()
    base = d.SourceLoader(BASE, None)
    overlay = d.SourceLoader(CERT, None)

    class Sources:
        def available_modules(self):
            return base.available_modules() | OVERLAY

        def read(self, name):
            return (overlay if name in OVERLAY else base).read(name)

    try:
        parsed = d.build_closure(Sources(), list(CONTROL | WINNER | DIRECT | WITH_LENGTH))
    finally:
        base.close()
        overlay.close()
    sizes = [measure(d, parsed, extra) for extra in ({}, WINNER, DIRECT, THIN, SHIFT, WITH_LENGTH)]
    print("R4 bytes", *sizes)
    print("growth", *(n - sizes[0] for n in sizes[1:]))


if __name__ == "__main__":
    main()
