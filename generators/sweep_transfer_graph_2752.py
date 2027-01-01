"""Generate src/Uniform2752SweepTransferGraph.lean: the universal deduplicated
transfer DAG for guard = false (8,937 edges) and guard = true (27,522 edges),
matching Uniform2754WorkerThreeEarlyRates.graph(guard).
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
import Uniform2754WorkerThreeEarlyRates as R  # noqa: E402


def fmt_vec8(v) -> str:
    return "#[" + ",".join(str(x) for x in v) + "]"


def emit_graph(guard: bool, prefix: str) -> list[str]:
    init, layers = R.graph(guard)
    out: list[str] = []
    if guard:
        out.append(f"def {prefix}Init : Array (Array ℕ × Array ℕ) := #[")
        for i, (a, b) in enumerate(init):
            comma = "," if i + 1 < len(init) else ""
            out.append(f"  ({fmt_vec8(a)}, {fmt_vec8(b)}){comma}")
        out.append("]")
    out.append(f"def {prefix}Layers : Array (ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) := #[")
    for li, (n, forms, edges) in enumerate(layers):
        forms_s = "#[" + ",".join(fmt_vec8(f) for f in forms) + "]"
        # Pack edges compactly as (i, j) pairs, 16 per line
        edge_lines = []
        for idx in range(0, len(edges), 16):
            chunk = edges[idx : idx + 16]
            edge_lines.append("    " + ",".join(f"({a},{b})" for a, b in chunk))
        edges_s = "#[\n" + ",\n".join(edge_lines) + "\n  ]"
        comma = "," if li + 1 < len(layers) else ""
        out.append(f"  ({n}, {forms_s}, {edges_s}){comma}")
    out.append("]")
    return out


def main() -> None:
    lines: list[str] = [
        "import Uniform2752SweepTransfer",
        "",
        "/-!",
        "# Universal deduplicated transfer DAG (`guard = false` and `guard = true`)",
        "",
        "Regenerate with `python3 -IB generators/sweep_transfer_graph_2752.py`.",
        "-/",
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferGraph",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransfer",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "",
    ]
    lines.extend(emit_graph(False, "plain"))
    lines.append("")
    lines.extend(emit_graph(True, "guard"))
    lines.extend([
        "",
        "/-- Fast DAG evaluation of `transfer(choices, s, guard)`. -/",
        "def evalTransferDAG (choices : Array (Array ℕ)) (s : ℕ) (guard : Bool) : ℕ :=",
        "  let initVals : Array ℕ :=",
        "    if guard then",
        "      let A := choices.getD (s - 9) #[]",
        "      guardInit.map fun (x, y) => max (dot8 A x) (dot8 A y)",
        "    else #[0]",
        "  let layers := if guard then guardLayers else plainLayers",
        "  let finalVals := layers.foldl (fun (vals : Array ℕ) (layer : ℕ × Array (Array ℕ) × Array (ℕ × ℕ)) =>",
        "    let (n, forms, edges) := layer",
        "    if n > s then vals",
        "    else",
        "      let A := choices.getD (s - n) #[]",
        "      let new := forms.map (dot8 A)",
        "      edges.map fun (i, j) => vals.getD i 0 + new.getD j 0) initVals",
        "  finalVals.foldl max 0",
        "",
        "/-- Fast triple transfer checker using the deduplicated DAG. -/",
        "def checkTripleTransferDAG (tr : SweepSelectionCert.TripleCertData)",
        "    (sp : SweepDirected.SweepParams) : Bool :=",
        "  let u := 16 * 2 ^ tr.k",
        "  let choices : Array (Array ℕ) :=",
        "    Array.ofFn (n := 36) fun t => ((tr.early.getD t.val ⟨0, 0, []⟩).A).toArray",
        "  let okTurns := (List.range 46).all fun s =>",
        "    let x := if u * 2^s ≤ 1024 then 0 else evalTransferDAG choices s false",
        "    checkTurnPrice u tr.q tr.e s x (tr.P.getD s 0) choices",
        "  let xg := evalTransferDAG choices 44 true",
        "  let okGuard := checkGuardPrice u tr.q tr.e xg tr.g choices",
        "  let okBlockP := (List.range 11).all fun b =>",
        "    let mx := max (max (tr.P.getD (4*b) 0) (tr.P.getD (4*b+1) 0))",
        "                  (max (tr.P.getD (4*b+2) 0) (tr.P.getD (4*b+3) 0))",
        "    decide (mx ≤ sp.P.getD b 0)",
        "  let okRho := (List.range 44).all fun s =>",
        "    decide (tr.rho88.getD s 0 ≤ sp.rho.getD s 0)",
        "  let okG := decide (tr.g ≤ sp.guard)",
        "  okTurns && okGuard && okBlockP && okRho && okG",
        "",
        "end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferGraph",
        "",
    ])
    out = ROOT / "src" / "Uniform2752SweepTransferGraph.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
