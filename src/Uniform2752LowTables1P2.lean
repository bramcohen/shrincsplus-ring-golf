import Uniform2752LowTripleReplay
import Uniform2752LowTables1P1

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht1` (leaf weight 2), part 2 of 6, as a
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
private def pack8 := LowReplay.readLines 32 0x13002dc6c1a42e854bf846956c0ce1e00310061a172839cea3f6a25d7f21c035c03045a481693979afae5ec14a03b9a1236b07f1595aa156913818c03f8c3028227dacbccbb37abab10c0463556a7b47b9de9ebcec3c1411c04ad63f61d47a569d49d47b7d50de052f4fa016a78602c5a91a159b0e6058ccfad54e771f5f09ee6e36c0a2061b12bcede75773257013cccf0a40684e85d0f4745cff906d083f308e07403a6516472a5aeb335abc970b407cbd91af6a7184ec7a013a47c0c209462116cec6efb143cae74b2808c0b173bb94d06c8cd03e1880b3003e0c7979ab0946b1392c5908cdf40580d6d3b53a6a6a2d7629d51508404e10542a56f5867f03a0e385c46e03c12987f274b06688f0c978a3a4103615c7c75b27a64edcdc909be67c0321a3c7e31dd66328ac88757f4f702020f170205d261266bc244d14840182585630796060111024102b9ef0142e3df7d7ba25e6bb92f4b7811b0103487eb4f0cc5d78855c317396500e3f513120ffc5c2df6d20e2ef4e00c4c73776e3765af1e0f485b001700863221afad7c595c101e96dc46a0046e67e02951458c300c54563bda0048968877dd00578d8d9b0de5109002917a3e19f7057406438d9b78680029a8e2b96cd256f33ad635a2e0e

noncomputable section


noncomputable def ls8 : List Line := pack8.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.expand 512 131110512847676169873 pack8)
noncomputable def c8 : Cert := .linear 512 1185 2283 7 0 131110512847676169873 [] ls8 (List.replicate ls8.length 131110512847676169873) rows8 c7 c7
theorem ok8 : c8.check zn 2 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 2 := ⟨ok8, ln8, rw8, all7, all7⟩

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T1
