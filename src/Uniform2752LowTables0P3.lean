import Uniform2752LowTripleReplay
import Uniform2752LowTables0P2

/-!
Repacked from the original child certificates by docs/reduction/scripts/LowTripleReplay2752.py.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht0` (leaf weight 1), part 3 of 3, as a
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
private def pack8 := LowReplay.readLines 32 0x538014d7ac17f10b6dd35d044c609ab0016f1628dc70652f9572bdc46584a018d3c9cecd025fa48c97255df99401b9f27ef10fd3d22ac703d52667c01e4fb02984f91a1f076080cda6ce021f3e62f98f43d0f20539d6d25a202606646718efaa5967e5dc19a41c029702377b0ec6f06b5f2b135b3fc02ee6766b22e7f67419cda69e32ee03305699430e51a54097464a0541c039731edc46e13b1a904fe290334c0463659e562db2e7747d71362a16c051488d72ded712e3209e6de61214057f582cb9ad4e518872ac545224806f48acdfeacecaa58c278fa1a190089cad87c20c9bf67201b3aed81520a8e5f8d9b2c5582c2c14409d80de0e041520528bfcd0ebad448e23088110b335377cbc429ed9129288106c14e8473f11cb8c66cb6824841304c1855c8d530ab6675eb844985ac04c1f063a69b7cb2c5ac5716ae905030273d8ef3cfeaf84fc32d2df9e10202efad87b196ad3164048357eea01435c93351290ab92d8519229cad018421b6b20ad2a91ec3247ca238c0144c961c2b128a7816789b2b3a7c0126d727daee22a3c0e254952513b0087e7f26d3c18a25e0ad49b2d4a70049be6312bdc0a073f000008fff2002a173dbaf460a024abf031984a0002a76ad53dc8e9fd567dfd284582

noncomputable section


noncomputable def ls8 : List Line := pack8.map Prod.fst
open scoped Uniform2752.ChildRepair.LowReplay in
noncomputable def rows8 : List Row :=
  eval% (LowReplay.expand 512 218891573114239263954 pack8)
noncomputable def c8 : Cert := .linear 512 2430 10611 12 0 218891573114239263954 [] ls8 (List.replicate ls8.length 218891573114239263954) rows8 c7 c7
theorem ok8 : c8.check zn 1 = true := by decide +kernel
theorem ln8 : c8.checkLines zn = true := by decide +kernel
theorem rw8 : c8.checkRows = true := by decide +kernel
theorem all8 : c8.OK zn 1 := ⟨ok8, ln8, rw8, all7, all7⟩

/-- The root of `ht0` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht0 = .join 124 10611 898520 c8.shape c8.shape := rfl

/-- The table of the left child of the root of `ht0`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 1 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

/-- The table of the right child of the root of `ht0`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z 1 c8.shape c8.table :=
  Cert.sound hz hn c8 all8

#print axioms shape_eq
#print axioms childL
#print axioms childR

#print axioms ok8
#print axioms ln8
#print axioms rw8
#print axioms all8

end
end Uniform2752.ChildRepair.Low2752T0
