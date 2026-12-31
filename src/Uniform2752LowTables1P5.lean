import Uniform2752LowTripleReplay
import Uniform2752LowTables1P4

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht1` (leaf weight 2), part 5 of 6, as a
`Uniform2752.ChildRepair.Cert`. Linear nodes have no offset (`Cert.linear` with `ks = []`, main's `fits`). Each node is checked by
`decide +kernel`; `Cert.sound` gives the `Table` of each child of the root join
`join 78 9270 1090041`: `childL`, `childR`, with `shape_eq` tying them to `ht1`. The root join
itself is priced by its root bill, not here.

These tables are proved with no hypothesis beyond `1 ≤ z` and `z * S ≤ zn`. Two assumptions remain
in the strict budget they feed (`scripts/budget2752/README.md`):
* the FS reserve 96, which bounds the extra calls per visit (open until the 2,752 signer image's
  count is known);
* `ZR` and the slot weights, kept from 2,753.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Uniform2752.ChildRepair.Low2752T1
open Uniform2752.Reuse Uniform2752.ChildRepair
private def inputLines15 : List Line := [⟨18805321223304653123, 5273570542012, 1⟩, ⟨18806669238954298690, 4963824298742, 1⟩, ⟨18808017254488037399, 4688494328398, 1⟩, ⟨18813124567611483566, 3817671182693, 1⟩, ⟨18815812456059909247, 3427883237903, 1⟩, ⟨18823262893000545748, 2607170770468, 1⟩, ⟨18828781941476889854, 2159268759796, 1⟩, ⟨18834545573721017555, 1791945419133, 1⟩, ⟨18838793253105664448, 1577416154751, 1⟩, ⟨18846117977876984511, 1281114406578, 1⟩, ⟨18850966701372711495, 1124804813449, 1⟩, ⟨18859901054380857271, 896824446717, 1⟩, ⟨18867823975953321769, 744641502431, 1⟩, ⟨18875898930665051154, 623701989691, 1⟩, ⟨18882527954805887707, 544879486087, 1⟩, ⟨18892174792184751425, 452253045169, 1⟩, ⟨18902158916668931016, 378362247861, 1⟩, ⟨18906564034900160907, 351468973633, 1⟩, ⟨18913173099287046729, 315887124589, 1⟩, ⟨18924289813953265916, 266617553920, 1⟩, ⟨18929345866607769431, 247966038505, 1⟩, ⟨18937025186762032830, 223019616373, 1⟩, ⟨18941968069759251501, 208876565494, 1⟩, ⟨18949348808348315662, 190012095449, 1⟩, ⟨18954972168480169757, 177507736336, 1⟩, ⟨18963672655123626387, 160307646094, 1⟩, ⟨18969416137147289483, 150392816599, 1⟩, ⟨18978392262857046219, 136502629149, 1⟩, ⟨18986616480243707843, 125613614018, 1⟩, ⟨18995051125507033114, 115513366780, 1⟩, ⟨19004847304860216900, 105392928044, 1⟩, ⟨19012634062485027934, 98260247300, 1⟩]

noncomputable section


noncomputable def ls15 : List Line := inputLines15
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows15 : List Row :=
  eval% (LowReplay.rows 512 131110512847676169873 inputLines15 [1, 1, 2, 2, 4, 6, 7, 8, 10, 12, 16, 25, 29, 34, 39, 60, 56, 43, 78, 89, 72, 81, 82, 114, 109, 144, 131, 213, 155, 260, 242, 158] 0 0)
noncomputable def c15 : Cert := .linear 512 1185 2283 7 0 131110512847676169873 [] ls15 (List.replicate ls15.length 131110512847676169873) rows15 c7 c14
theorem ok15 : c15.check zn 2 = true := by decide +kernel
theorem ln15 : c15.checkLines zn = true := by decide +kernel
theorem rw15 : c15.checkRows = true := by decide +kernel
theorem all15 : c15.OK zn 2 := ⟨ok15, ln15, rw15, all7, all14⟩

#print axioms ok15
#print axioms ln15
#print axioms rw15
#print axioms all15

end
end Uniform2752.ChildRepair.Low2752T1
