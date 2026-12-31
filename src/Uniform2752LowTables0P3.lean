import Uniform2752LowTripleReplay
import Uniform2752LowTables0P2

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht0` (leaf weight 1), part 3 of 3, as a
`Uniform2752.ChildRepair.Cert`. Linear nodes have no offset (`Cert.linear` with `ks = []`, main's `fits`). Each node is checked by
`decide +kernel`; `Cert.sound` gives the `Table` of each child of the root join
`join 124 10611 898520`: `childL`, `childR`, with `shape_eq` tying them to `ht0`. The root join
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

namespace Uniform2752.ChildRepair.Low2752T0
open Uniform2752.Reuse Uniform2752.ChildRepair
private def inputLines8 : List Line := [⟨19166570688276874626, 5752415186503, 1⟩, ⟨19167965148293465248, 5547468094000, 1⟩, ⟨19169359608158945266, 5356655304416, 1⟩, ⟨19177981623097545895, 4346393042444, 1⟩, ⟨19184224065998180667, 3760578197265, 1⟩, ⟨19201121718549297788, 2631487543444, 1⟩, ⟨19208393586408825740, 2271422776681, 1⟩, ⟨19219442934455901357, 1848070801736, 1⟩, ⟨19226735699519962858, 1614215895243, 1⟩, ⟨19237213508008278497, 1348292025983, 1⟩, ⟨19251862311159916805, 1065987820990, 1⟩, ⟨19268217710148421036, 836147521925, 1⟩, ⟨19278897128677868563, 718370633870, 1⟩, ⟨19294592803881429121, 585618856894, 1⟩, ⟨19310539012900687395, 481584284308, 1⟩, ⟨19335504348162820568, 362706398425, 1⟩, ⟨19355334793070096088, 295906852368, 1⟩, ⟨19378050594864953882, 238980329461, 1⟩, ⟨19405537490867344466, 188890572237, 1⟩, ⟨19415350261020286561, 174554790255, 1⟩, ⟨19433849829563905578, 150779785905, 1⟩, ⟨19461093754289400067, 123372269091, 1⟩, ⟨19478531560188561925, 109567068696, 1⟩, ⟨19491411243784890851, 100717507985, 1⟩, ⟨19511546779578078043, 88987515864, 1⟩, ⟨19526101200201957786, 81658000268, 1⟩, ⟨19546696545606424274, 72912934860, 1⟩, ⟨19568599910045977818, 65092981954, 1⟩, ⟨19587230285533795622, 59317155720, 1⟩, ⟨19610355342978995679, 53316216678, 1⟩, ⟨19628146869885846629, 49269524195, 1⟩, ⟨19651137247274911241, 44758862840, 1⟩]

noncomputable section


noncomputable def ls8 : List Line := inputLines8
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.rows 512 218891573114239263954 inputLines8 [1, 1, 2, 4, 9, 10, 12, 10, 16, 24, 38, 38, 54, 68, 111, 169, 200, 292, 266, 182, 422, 526, 375, 510, 526, 721, 871, 830, 1226, 1061, 1368, 668] 0 0)
noncomputable def c8 : Cert := .linear 512 2430 10611 12 0 218891573114239263954 [] ls8 (List.replicate ls8.length 218891573114239263954) rows8 c7 c7
theorem ok8 : c8.check zn 1 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 1 := ⟨ok8, ln8, rw8, all7, all7⟩

/-- The root of `ht0` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht0 = .join 124 10611 898520 c8.shape c8.shape := rfl

/-- The table of the left child of the root of `ht0`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 1 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

/-- The table of the right child of the root of `ht0`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 1 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

#print axioms shape_eq
#print axioms childL
#print axioms childR

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T0
