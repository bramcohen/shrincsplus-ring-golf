import Uniform2752LowTripleReplay
import Uniform2752LowTables2P2

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht2` (leaf weight 2), part 3 of 3, as a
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
private def pack8 := LowReplay.readLines 32 0x5ba0146afcc5231d4e1a9424bf4f0bf6016a1b795c317c167f81b3541a86e018a4ea220113767d956949d19a5401b9ba30e5f0dec0ed1630cd7f6f001ed66356f708ed3954b936fbf58e021772be36f056e76cd34ece065c20259fb9dd2f009f7ab9f0cc3be3c20289513e63afdbc05e987a1ed945802d43519eccf9b6ae429755666308032ec475ae8f59ec42e68e9e4332603735541192f2ed4e6b216398e24e03ea5351a76eefbb77dea112b02080442eba50f0ec726c8b583cf7a25004d0d11db18e8f23dfad5597fb20e05869e5ce3ee54816776f5f63323806bb9cbb130e04b769357593ae1840852dc96fa4db7d127a5cd51c01420a500f65ad8d6fbeee94038a2a0be0d337950076d243bbcffb619ba0a80f5b856a6cacf8aaba0dffbb6c088147718282bacac24542865572204a1937807f582c792a22923d2e160381d0189c9466c5934fc5c29b7d3036241d5f718ecc29c931b2a575b50242d55d776ce2bfbfa2f80b5e4c402234b965bbc2abdf672f61dfa1930204d2700aed92b9b788cd3e5d2fe0126876f6a5442b6b778e4be4f777006875dbd99c7cb4555679046e73c00493a3688bc3cb38ad8f47a4fb6500298d5ff51db8b33ee9e1c4feff80029e69f255b08b2f2face8a869f3

noncomputable section


noncomputable def ls8 : List Line := pack8.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.expand 512 222853393541584539480 pack8)
noncomputable def c8 : Cert := .linear 512 2482 10988 12 0 222853393541584539480 [] ls8 (List.replicate ls8.length 222853393541584539480) rows8 c7 c7
theorem ok8 : c8.check zn 2 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 2 := ⟨ok8, ln8, rw8, all7, all7⟩

/-- The root of `ht2` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht2 = .join 90 10988 1328199 c8.shape c8.shape := rfl

/-- The table of the left child of the root of `ht2`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

/-- The table of the right child of the root of `ht2`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 2 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

#print axioms shape_eq
#print axioms childL
#print axioms childR

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T2
