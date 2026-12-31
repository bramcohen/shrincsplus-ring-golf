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
private def pack15 := LowReplay.readLines 32 0x13c02dc188c6087da71f252e97c5e1e403113d0ea587bec7ee88bbae44208035ca4431f879bfa5bca3b081a13603a7e4f478477e0317e780efc31aa03f9061a63a760cb36139db8cb106046083887ae740e778f33a0f8b12004aa6291d1c72c7fce556eb9930da052a892362070d96c26dad1f1d0e40587b34f7b26f99c57de92b00e0a40614406e7ec6df6399c0cab42d0a2067da0290ea6cdd4131f9386be09007377daf3d26b28bc611aa37570b207c274a08006a09552133a40fc09c09318ae00da67916ba3e7a6a490560a3aa5ddc826619bd18766718b0700b0304b756a651f5630408bbc80780d298c3a36262e7ce0e2c2e54104e0fdbab2490e60c3721879692db0441226f1232765f4aa119277541203a15ac02f39be5d7f9f0ab4bcf290321a19dce1dfa5bbd415bd62d7b702020bc72ec51259c16569409a24701825490bcfd6458adc732a75f2bf0142de8aa8bcfe570d6a6c86381c0010342708a52fa561bf68db8c0cd300e3ed7ce511e854d456aa70514fe00c4be0ef9ac48539a9df0b16d5d400863c3b86841e51f31bd03d2347f0046f1bdde92ca515a51e37a825ae0048874013f49c503800b372d581700290775f7d5ec4feb607e4230d42002997b29903784f9ec048a302943

noncomputable section


noncomputable def ls15 : List Line := pack15.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows15 : List Row :=
  eval% (LowReplay.expand 512 131110512847676169873 pack15)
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
