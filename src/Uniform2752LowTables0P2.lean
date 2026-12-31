import Uniform2752LowTripleReplay
import Uniform2752LowTables0P1

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht0` (leaf weight 1), part 2 of 3, as a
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
private def inputLines7 : List Line := [⟨18734760838507862716, 4327614939716, 1⟩, ⟨18735920477954046827, 4068800846143, 1⟩, ⟨18737041893521514357, 3846165236017, 1⟩, ⟨18738724016709829576, 3554484433018, 1⟩, ⟨18743170580000142078, 2900003041706, 1⟩, ⟨18746737516102223764, 2502618084873, 1⟩, ⟨18751994695116769778, 2022166562781, 1⟩, ⟨18756142552202503739, 1730163605060, 1⟩, ⟨18763099245013175751, 1363582730524, 1⟩, ⟨18769873571302910442, 1100680724813, 1⟩, ⟨18774274192484899999, 962717240686, 1⟩, ⟨18781813088057437321, 782868135453, 1⟩, ⟨18786634653363754103, 689329055622, 1⟩, ⟨18795667273922365414, 554975555712, 1⟩, ⟨18802786904470455780, 473432008169, 1⟩, ⟨18806637369443243757, 436425327242, 1⟩, ⟨18812091187436041999, 391046072951, 1⟩, ⟨18820038992290759439, 335559409470, 1⟩, ⟨18824036755529349589, 312204032040, 1⟩, ⟨18829774258185888410, 282799550750, 1⟩, ⟨18840464656345550724, 237374219529, 1⟩, ⟨18845326773710673424, 220363399956, 1⟩, ⟨18852104627372347758, 199626808714, 1⟩, ⟨18861704376544334013, 174902898807, 1⟩, ⟨18870891641373483487, 154503739725, 1⟩, ⟨18878307490882856165, 140144450806, 1⟩, ⟨18884665163045836130, 129347928489, 1⟩, ⟨18893472912088852010, 116382252705, 1⟩, ⟨18898746174286532559, 109696489000, 1⟩, ⟨18907659020402712581, 99490115317, 1⟩, ⟨18916200658425620642, 91135928399, 1⟩, ⟨18923429365934164733, 84913295598, 1⟩]

noncomputable section


noncomputable def ls7 : List Line := inputLines7
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows7 : List Row :=
  eval% (LowReplay.rows 512 134503781077752357389 inputLines7 [1, 1, 1, 2, 5, 4, 6, 9, 14, 12, 19, 19, 31, 39, 32, 32, 45, 55, 46, 79, 98, 81, 120, 121, 129, 141, 177, 214, 165, 291, 272, 169] 0 0)
noncomputable def c7 : Cert := .linear 512 1214 2430 8 0 134503781077752357389 [] ls7 (List.replicate ls7.length 134503781077752357389) rows7 c6 c6
theorem ok7 : c7.check zn 1 = true := by decide +kernel
theorem ln7 : c7.checkLines zn = true := by decide +kernel
theorem rw7 : c7.checkRows = true := by decide +kernel
theorem all7 : c7.OK zn 1 := ⟨ok7, ln7, rw7, all6, all6⟩

#print axioms ok7
#print axioms ln7
#print axioms rw7
#print axioms all7

end
end Uniform2752.ChildRepair.Low2752T0
