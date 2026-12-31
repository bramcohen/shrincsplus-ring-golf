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
private def pack7 := LowReplay.readLines 32 0x16a026f3b36410722fe20259ba0ef234029f8a63278707c35934c49d3a1ee02e40a6a7d46e5ddceafe3f57b17e03153d26fd86d07e496d4effcc19c035d591154c6b4855fa828e44b12a039a491595269ff1e1de9970f316a03f7f9df858683ba53f3b1f4680e0045b98b561666a205335e3977f0f004a5c3c33006591604f7abc2bd0cc0531a87c2aa63d10d7f55eb1350c60599b513e9862acfc66ea5e15708606054e502ae61a8aa379d71ba10c006c4360fc0e600c78e18d393b10c407d022984745e2e27452690a5508a097fa5897e45bd21f025ea2afe0500a5818f13c45add284f31da8670520b89691632e59b3b1a0e46744905a0d66f55eda6582ebe1b329bea904a103f159a4d6565c31e1d19bc2b02c12f32543370550682774c749fb02a15a14e5d64a53ed8c54a3273b7020199ab767462529f43c80e892b701e1e114a91c2e5170eaefd71b34c01624312a321ce502c97057d24d610142ae43b164ba4f16d7c1213e0de00c33d94f34b7a4df8d61967aa60e00e3db42f040284cfc34cf52650c900a516c2ae4e884b87943b2ef141b0066360bb1468c4a96f8971fdbc640026b8880b2c244a3b1c9cb905f3a00271c2116436649fddf4abfe69c80028a01c9e5a32492834d991be177

noncomputable section


noncomputable def ls7 : List Line := pack7.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows7 : List Row :=
  eval% (LowReplay.expand 512 135420553678044752279 pack7)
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
