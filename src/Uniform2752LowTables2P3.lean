import Uniform2752LowTripleReplay
import Uniform2752LowTables2P2

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht2` (leaf weight 2), part 3 of 3, as a
`Uniform2752.ChildRepair.Cert`. Linear nodes have no offset (`Cert.linear` with `ks = []`, main's `fits`). Each node is checked by
`decide +kernel`; `Cert.sound` gives the `Table` of each child of the root join
`join 90 10988 1328199`: `childL`, `childR`, with `shape_eq` tying them to `ht2`. The root join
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

namespace Uniform2752.ChildRepair.Low2752T2
open Uniform2752.Reuse Uniform2752.ChildRepair
private def inputLines8 : List Line := [⟨19252659351716391411, 5443058576772, 1⟩, ⟨19253995194786246648, 5251402469084, 1⟩, ⟨19255331037716478821, 5072813841950, 1⟩, ⟨19258893284810352444, 4651146333758, 1⟩, ⟨19269626883677157239, 3589379795489, 1⟩, ⟨19283138775762719486, 2650934703817, 1⟩, ⟨19302259981136404883, 1811590012437, 1⟩, ⟨19310302909210944708, 1557709698673, 1⟩, ⟨19323196891497592245, 1240892935286, 1⟩, ⟨19336544733574576083, 996638870067, 1⟩, ⟨19345540002317413910, 866442803905, 1⟩, ⟨19359888842032502562, 703179342173, 1⟩, ⟨19381428712464431980, 527679837029, 1⟩, ⟨19393691578294213050, 453585305659, 1⟩, ⟨19414946450512251434, 354342874476, 1⟩, ⟨19435232685156291008, 285999413202, 1⟩, ⟨19456877952643732398, 231339317400, 1⟩, ⟨19479336569661683251, 189866895135, 1⟩, ⟨19495840755502913531, 165465877900, 1⟩, ⟨19511606554086592378, 146420869240, 1⟩, ⟨19523029033184989872, 134529846587, 1⟩, ⟨19540789920502528398, 118558951625, 1⟩, ⟨19552919029285822019, 109356232052, 1⟩, ⟨19571354133849265766, 97201475430, 1⟩, ⟨19589462516695703257, 87149900573, 1⟩, ⟨19602471169586676670, 80796774039, 1⟩, ⟨19624126880901156358, 71866642871, 1⟩, ⟨19639867663180853183, 66222926715, 1⟩, ⟨19662365147658243455, 59287635759, 1⟩, ⟨19687318479231556889, 52923011328, 1⟩, ⟨19706650806359118874, 48601221857, 1⟩, ⟨19731643984494982384, 43847148177, 1⟩]

noncomputable section


noncomputable def ls8 : List Line := inputLines8
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.rows 512 222853393541584539480 inputLines8 [1, 1, 2, 3, 9, 16, 17, 18, 27, 28, 37, 68, 84, 95, 161, 194, 284, 263, 296, 260, 295, 403, 388, 556, 481, 737, 711, 888, 1322, 1079, 1531, 733] 0 0)
noncomputable def c8 : Cert := .linear 512 2482 10988 12 0 222853393541584539480 [] ls8 (List.replicate ls8.length 222853393541584539480) rows8 c7 c7
theorem ok8 : c8.check zn 2 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 2 := ⟨ok8, ln8, rw8, all7, all7⟩

/-- The root of `ht2` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht2 = .join 90 10988 1328199 c8.shape c8.shape := rfl

/-- The table of the left child of the root of `ht2`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

/-- The table of the right child of the root of `ht2`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

#print axioms shape_eq
#print axioms childL
#print axioms childR

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T2
