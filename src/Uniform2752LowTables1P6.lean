import Uniform2752LowTripleReplay
import Uniform2752LowTables1P5

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht1` (leaf weight 2), part 6 of 6, as a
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
private def inputLines16 : List Line := [⟨19365444545217536023, 6622365516202, 1⟩, ⟨19367029729741334350, 6383632907042, 1⟩, ⟨19368614914073925246, 6161556088099, 1⟩, ⟨19376604967486738358, 5213532501346, 1⟩, ⟨19386307029396116460, 4205476983668, 1⟩, ⟨19403230392471973715, 3020721344993, 1⟩, ⟨19410221418703487152, 2652054659082, 1⟩, ⟨19421746818594275905, 2166089487146, 1⟩, ⟨19430432568059814401, 1876042410696, 1⟩, ⟨19446230607893311177, 1455716611377, 1⟩, ⟨19459035916061321715, 1200950963865, 1⟩, ⟨19475284932045473144, 956145903032, 1⟩, ⟨19489807511338659492, 790199850041, 1⟩, ⟨19508495665684518117, 628375454740, 1⟩, ⟨19521949807063268106, 538932205434, 1⟩, ⟨19546055868399227481, 414892006353, 1⟩, ⟨19566131085338693178, 340306748516, 1⟩, ⟨19590424671906643144, 272507388637, 1⟩, ⟨19613323922556964692, 224913480972, 1⟩, ⟨19629344676759417963, 197793454984, 1⟩, ⟨19646164924554175954, 174577456497, 1⟩, ⟨19658127206291948595, 160309670034, 1⟩, ⟨19676665991995532294, 141191927843, 1⟩, ⟨19688626889671299251, 130590220339, 1⟩, ⟨19705926952290059160, 117225586059, 1⟩, ⟨19739465745229381016, 96384904682, 1⟩, ⟨19761184655867657206, 85849995451, 1⟩, ⟨19777538690749201774, 78973065921, 1⟩, ⟨19798230146911495925, 71265989126, 1⟩, ⟨19816904930174879889, 65347108334, 1⟩, ⟨19843732887201343209, 58003780341, 1⟩, ⟨19871940075104240770, 51600741951, 1⟩]

noncomputable section


noncomputable def ls16 : List Line := inputLines16
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows16 : List Row :=
  eval% (LowReplay.rows 512 211161886565311864376 inputLines16 [1, 1, 3, 2, 9, 9, 9, 13, 14, 25, 32, 41, 55, 68, 86, 146, 174, 240, 214, 261, 223, 256, 310, 324, 615, 884, 618, 599, 918, 974, 1468, 678] 0 0)
noncomputable def c16 : Cert := .linear 512 2283 9270 12 0 211161886565311864376 [] ls16 (List.replicate ls16.length 211161886565311864376) rows16 c8 c15
theorem ok16 : c16.check zn 2 = true := by decide +kernel
theorem ln16 : c16.checkLines zn = true := by decide +kernel
theorem rw16 : c16.checkRows = true := by decide +kernel
theorem all16 : c16.OK zn 2 := ⟨ok16, ln16, rw16, all8, all15⟩

/-- The root of `ht1` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht1 = .join 78 9270 1090041 c9.shape c16.shape := rfl

/-- The table of the left child of the root of `ht1`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c9.shape c9.table :=
  Cert.sound hz hn c9 all9

/-- The table of the right child of the root of `ht1`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c16.shape c16.table :=
  Cert.sound hz hn c16 all16

#print axioms shape_eq
#print axioms childL
#print axioms childR

#print axioms ok16
#print axioms ln16
#print axioms rw16
#print axioms all16

end
end Uniform2752.ChildRepair.Low2752T1
