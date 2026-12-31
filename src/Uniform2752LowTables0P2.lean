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
private def pack7 := LowReplay.readLines 32 0x1520278a7421dc69d86bf68b38afd22002a703fd09e683d846c97828a224602e54255dea6657fb3b550600514a03314d72c50645d584029f0fcf1ac03631d87d426331982fa85662a16203c3b798352613cee9198a956211a041428539ec5fd38a432ab24e5102047f247f29a5e2dff72ef461df0f2051720ce0ee5c23c32665b10bd0f005cf55ebb145a021469f06d16e0a20669d5d46285880cda972ed6100c406e89364a12576c6c8acc74f8409e083b055623c550cbec63f6e29a05c091619ef05053c69b1f43939d506e09c41cc7e7c52e35c02a7dc30f05a0b6185314ee511f943a561b70f0400cb39f405144fe990bb14056ed0400dc757e4bd24f0eb11745405e404e1026e3de1004d79fcd4a93c7e603e140fe6d4f0c4b788ae6eca547702616c8d277c3a4a6677e47722c890261c04cd69adc48b9ee85ed89c9f0182008b5e029a47bfc90e880a9ea01c27af7ba8238463eb5a28690dc7012325ab92fc8844b3446e49e663b00c3ada50a0fba43c77d2a871c9f200848d5f52ec12429ca7248c3079400a5466b4d635441d1e564175f2fe0046772f9060f440d5236101203c80026ff02a0126240758543cf65f75002766aedbb27e4035c68546afb6b0027df33e704883ff3db8bb291abc

noncomputable section


noncomputable def ls7 : List Line := pack7.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows7 : List Row :=
  eval% (LowReplay.expand 512 134503781077752357389 pack7)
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
