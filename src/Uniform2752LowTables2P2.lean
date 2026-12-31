import Uniform2752LowTripleReplay
import Uniform2752LowTables2P1

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht2` (leaf weight 2), part 2 of 3, as a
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
private def inputLines7 : List Line := [⟨18776214165765480823, 4741883964697, 1⟩, ⟨18779973014085593544, 3908697792947, 1⟩, ⟨18781050351326879546, 3694813091346, 1⟩, ⟨18782666357039021156, 3414597083974, 1⟩, ⟨18786899177247806491, 2797656811332, 1⟩, ⟨18793454505338228937, 2120127881236, 1⟩, ⟨18797898819943704078, 1781513430461, 1⟩, ⟨18802930298895196382, 1473741632093, 1⟩, ⟨18807816478199532897, 1243549372647, 1⟩, ⟨18813522113102721868, 1033112948247, 1⟩, ⟨18818841058642268855, 879759145521, 1⟩, ⟨18824721834320229303, 743204645669, 1⟩, ⟨18829664560708274683, 651109734840, 1⟩, ⟨18835675550651628587, 558222856811, 1⟩, ⟨18843883145477602985, 460495451859, 1⟩, ⟨18850725648384029769, 396400046487, 1⟩, ⟨18855958683326457959, 355421620706, 1⟩, ⟨18860268129809476350, 326370085874, 1⟩, ⟨18870894377862498901, 268453593658, 1⟩, ⟨18879309051052921777, 232493448711, 1⟩, ⟨18886560422060039073, 206870577495, 1⟩, ⟨18891140038125805911, 192428941132, 1⟩, ⟨18896278131237105973, 178463695189, 1⟩, ⟨18904165121455276733, 159687514496, 1⟩, ⟨18908961527226931071, 149732829963, 1⟩, ⟨18916167729619793000, 136361999404, 1⟩, ⟨18924110111638647027, 123787062441, 1⟩, ⟨18929901779634676811, 115608160934, 1⟩, ⟨18937775286924541900, 105929848812, 1⟩, ⟨18943791287387813243, 99326579690, 1⟩, ⟨18953332344716827962, 90132650300, 1⟩, ⟨18960996795206574319, 83648688648, 1⟩]

noncomputable section


noncomputable def ls7 : List Line := inputLines7
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows7 : List Row :=
  eval% (LowReplay.rows 512 135420553678044752279 inputLines7 [1, 1, 1, 3, 5, 7, 6, 10, 11, 15, 16, 21, 22, 37, 45, 41, 40, 69, 98, 96, 67, 99, 102, 120, 112, 181, 149, 206, 191, 247, 282, 181] 0 0)
noncomputable def c7 : Cert := .linear 512 1237 2482 8 0 135420553678044752279 [] ls7 (List.replicate ls7.length 135420553678044752279) rows7 c6 c6
theorem ok7 : c7.check zn 2 = true := by decide +kernel
theorem ln7 : c7.checkLines zn = true := by decide +kernel
theorem rw7 : c7.checkRows = true := by decide +kernel
theorem all7 : c7.OK zn 2 := ⟨ok7, ln7, rw7, all6, all6⟩

#print axioms ok7
#print axioms ln7
#print axioms rw7
#print axioms all7

end
end Uniform2752.ChildRepair.Low2752T2
