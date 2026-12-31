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
private def pack16 := LowReplay.readLines 32 0x54c0180749ac7f3c7503656700482b7801b0296e5eb36319ec9f5f66e979c01e6dfb7bdd303ca0a1ec2c89172c0212f91640d2c1716c5016e6f54ae024c652b583277eea741a67d6e4d4027fa1df17723dd4bec9e43bf66e802ce1f9dbd51f0ab82d8637d984ce0369660fb171798428190b839828803ccf91406713c0dd7620fd0b326c041bf63b0471118f77e0e7240620004aa666e1250cfb28a787944331be0514b412ae30a532e8b6ca65d220a05c1ad1371106970fb97f3346b1ac068bbc6ba19030863114adcf541e007ee56985bafdf2b71d00b3cc815c09e77b9c8c8f88dc8e6a574e3a1240c132fb37a2f418a40bbe012590ac0faf5b9aef4eebe5eaf502fb0a0881249c310828ebc19728f5f94e506e16ff729a872e79b4ab8e14aea40521bd3d794b70e461c761216857804022f3c82dd32e0c6211386729f30322a5def16a62ddee3b513cf2ec901c36999aed590da6c3794b62e20101a3f0a9fd2654d87e7d4a7e282410124d2f58d4014d5ef58a618000b001257ea20ba3c2d461f3d3e5aef530127a653ec66e8d09ff87b9d053ec00497bbd816ac4ce7878e681dcfb6006b3532b94a46ccb24a520b5967e002b9c9c57f644cc582eda3a9674e002c0bc77d0354cbfe1361b37a017

noncomputable section


noncomputable def ls16 : List Line := pack16.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows16 : List Row :=
  eval% (LowReplay.expand 512 211161886565311864376 pack16)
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
