import Uniform2752LowTripleReplay
import Uniform2752LowTables1P2

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht1` (leaf weight 2), part 3 of 6, as a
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
private def inputLines9 : List Line := [⟨19399829957133041288, 6644177136944, 1⟩, ⟨19401420357332711868, 6404659034429, 1⟩, ⟨19403010757340254168, 6181851524122, 1⟩, ⟨19410895880960547595, 5245408537996, 1⟩, ⟨19420766047368841848, 4218869425182, 1⟩, ⟨19437291807143258845, 3054933152432, 1⟩, ⟨19455679682370967160, 2194819779950, 1⟩, ⟨19463776281889530258, 1921507609187, 1⟩, ⟨19480417506632708057, 1468956898631, 1⟩, ⟨19495150812351205661, 1178823609195, 1⟩, ⟨19509902446836610611, 959844819005, 1⟩, ⟨19522279893196028721, 815686334683, 1⟩, ⟨19543146327634096701, 631117133021, 1⟩, ⟨19556659016547087413, 541284659167, 1⟩, ⟨19580964709987505757, 416066191209, 1⟩, ⟨19601098708307740545, 341262666862, 1⟩, ⟨19625463505573062165, 273232217172, 1⟩, ⟨19648425468539666811, 225507715199, 1⟩, ⟨19664510637008650938, 198262132957, 1⟩, ⟨19681372589996537657, 174988699732, 1⟩, ⟨19693362997903252554, 160687366309, 1⟩, ⟨19712011461823382013, 141475829584, 1⟩, ⟨19723996387547332827, 130852824486, 1⟩, ⟨19741332029299635969, 117460688855, 1⟩, ⟨19762011628330870056, 104034856645, 1⟩, ⟨19774885488108116732, 96607725623, 1⟩, ⟨19795700267322161873, 86451907158, 1⟩, ⟨19812282755893925772, 79474190946, 1⟩, ⟨19833647695984540356, 71492896682, 1⟩, ⟨19852463297558287973, 65509018929, 1⟩, ⟨19879758123544115820, 58046693837, 1⟩, ⟨19907898564008186744, 51665696025, 1⟩]

noncomputable section


noncomputable def ls9 : List Line := inputLines9
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows9 : List Row :=
  eval% (LowReplay.rows 512 211161886565311864376 inputLines9 [1, 1, 2, 3, 9, 14, 16, 14, 27, 33, 36, 53, 73, 85, 147, 174, 240, 213, 262, 223, 258, 308, 324, 480, 378, 617, 639, 586, 913, 1003, 1469, 669] 0 0)
noncomputable def c9 : Cert := .linear 512 2283 9270 12 0 211161886565311864376 [] ls9 (List.replicate ls9.length 211161886565311864376) rows9 c8 c8
theorem ok9 : c9.check zn 2 = true := by decide +kernel
theorem ln9 : c9.checkLines zn = true := by decide +kernel
theorem rw9 : c9.checkRows = true := by decide +kernel
theorem all9 : c9.OK zn 2 := ⟨ok9, ln9, rw9, all8, all8⟩

#print axioms ok9
#print axioms ln9
#print axioms rw9
#print axioms all9

end
end Uniform2752.ChildRepair.Low2752T1
