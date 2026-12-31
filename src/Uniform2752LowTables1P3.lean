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
private def pack9 := LowReplay.readLines 32 0x53a0180f07ea33447104474379378b7a01b07b4839b3e316af96887a6c7d601e81489a633821e2faf7116657220214a9e0f5533f457f0f673ac4494025020fd4c52f35e324ea7978c4fe02841ded4ad2b87482d1d7bad14d202cfc89d06f26e819460b61afc2f403071ebdd8b240c4df51cce5283c0036b267bfaf1f74ce2f772370128803ceedf4b4d1b9b63656d8c0db268041e13baea118f21fc5e6941fd20404ad36d414b14ce14e82d85c4a1be0517c4750a912248181eda773920c05c52b021bb0e6603cc0ca82ba1aa069029d50ff0ad3adca00b817b1e007f3bd188a905ba7140213261515c09ee9ae18dd005176c940d07811260c1bef47ed2fbd8fa8ca43d65d0aa0fc0e28dfbef6735c28abab435092125e30669baf37340a7c1c323d06a17bd56371b6eed12211fb33b310481bef66b407aec118e852387633042224eeb996d6e8cb05fc4dc911d0362ac094eea8ee585882b724afd901c37ec58e94c6e1d3967a5b2e1920203fe0ae81adce0075972b81967801c58e90692560dbf21ea58626add0127ac906d483cd846bd30f630a7800698a956cdb18d615af5dcbf1b0b004b3ea620d834d45577b74594fd8002ba666da727ad3fb10598d939bc002c15efa2da60d3a0a8fb1e57e88

noncomputable section


noncomputable def ls9 : List Line := pack9.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows9 : List Row :=
  eval% (LowReplay.expand 512 211161886565311864376 pack9)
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
