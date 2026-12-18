"""Run one family of the CH15 source emitters in an isolated output directory."""
from __future__ import annotations

import argparse
from pathlib import Path
from typing import Callable


def emit(description: str, count: int, overlay: Callable) -> None:
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--index", type=int, choices=range(count), action="append",
                        help="restrict output to a selected index (repeatable)")
    parser.add_argument("--audit", action="store_true",
                        help="emit independent definitional equality checks instead of production")
    parser.add_argument("--check", action="store_true", help="also compile emitted modules")
    args = parser.parse_args()
    dest = args.out.resolve()
    if dest == Path(__file__).resolve().parent or (dest.exists() and
            (not dest.is_dir() or any(dest.iterdir()))):
        parser.error("--out must be a new or empty directory")
    modules = overlay(sorted(set(args.index or range(count))), args.audit)
    dest.mkdir(parents=True, exist_ok=True)
    for name, src in modules.items():
        with (dest / f"{name}.lean").open("xb") as file:
            file.write(src.encode("utf8"))
    print("Emitted", len(modules), "modules,", sum(len(s.encode("utf8")) for s in modules.values()),
          "bytes", flush=True)
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, modules)
