"""Materialize one measured CH15 closure with its local dependency order."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re

import Uniform2754ChainFootprint as ledger

IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")
DEVICE = re.compile(r"CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9]", re.I)


def relative(name: str) -> Path:
    parts = name.split(".")
    if any(not IDENT.fullmatch(p) or DEVICE.fullmatch(p) for p in parts):
        raise ValueError(f"unsafe module name {name!r}")
    return Path("src", *parts).with_suffix(".lean")


def write_new(file: Path, data: bytes) -> None:
    file.parent.mkdir(parents=True, exist_ok=True)
    with file.open("xb") as f:
        f.write(data)


def stage(graph: ledger.Graph, selected: list[str], dest: Path, verify: bool = False) -> dict:
    """Write originals and overlays together, verifying the complete output tree."""
    if not selected:
        raise ValueError("empty stage selection")
    view = graph.closure(selected)
    order = list(TopologicalSorter({n: view[n].imports for n in sorted(view)}).static_order())
    paths = {n: relative(n) for n in order}
    if len({p.as_posix().casefold() for p in paths.values()}) != len(order):
        raise ValueError("case-insensitive module collision")
    manifest = Path("manifest.jsonl")
    expected = {manifest, *paths.values()}
    expected.update(parent for p in paths.values() for parent in p.parents if parent.parts)
    expected_names = {p.as_posix() for p in expected}
    records = []
    for name in order:
        src = view[name]
        record = {"module": name, "path": paths[name].as_posix(), "sha256": src.digest,
                  "bytes": src.size, "imports": src.imports}
        records.append(json.dumps(record, separators=(",", ":")) + "\n")
    payload = "".join(records).encode("utf8")
    if not verify:
        dest.mkdir(parents=True, exist_ok=False)
        for name in order:
            body = graph.body(name)
            if ledger.Source.parse(body) != view[name]:
                raise ValueError(f"source changed during staging for {name}")
            write_new(dest / paths[name], body)
        write_new(dest / manifest, payload)
    if not dest.is_dir() or dest.is_symlink() or getattr(dest, "is_junction", lambda: False)():
        raise ValueError("invalid stage directory")
    found = set()
    pending = [dest]
    while pending:
        for p in pending.pop().iterdir():
            k = p.relative_to(dest).as_posix()
            if k not in expected_names or p.is_symlink() or getattr(p, "is_junction", lambda: False)():
                raise ValueError(f"unexpected stage entry {k}")
            found.add(k)
            if p.is_dir():
                pending.append(p)
            elif not p.is_file():
                raise ValueError(f"invalid stage entry {k}")
    if found != expected_names:
        raise ValueError("missing stage entries")
    if (dest / manifest).read_bytes() != payload:
        raise ValueError("dependency manifest changed")
    checked = {}
    for name in order:
        data = (dest / paths[name]).read_bytes()
        src = ledger.Source.parse(data)
        if src != view[name] or not set(src.imports) <= checked.keys():
            raise ValueError(f"invalid materialized source or topology for {name}")
        checked[name] = src
    info = ledger.describe(checked)
    return {k: info[k] for k in ("modules", "bytes", "largest", "sha256")} | {
        "manifest_sha256": sha256(payload).hexdigest()}
