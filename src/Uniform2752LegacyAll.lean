import Uniform2752ReplayCore
set_option autoImplicit false

/-! UNTESTED.  `Legacy use` (Uniform2752ReplayCore, ported from Uniform2754ReplayCore without FullPrice) holds for EVERY replay set
`use` once all 28 Alias29 load rows hold; the rows have no byte-target numeral (on main: `Alias29Bundle01to04 .. 27to28`; their
exported names were not checked).  This replaces `Uniform2754LegacyTen` and the 28 `Uniform2754LegacyRow*` files.  The theorem
itself is `Policy.Replay2752.legacy_of_rows` in ReplayCore; this module is only the alias kept for the import order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
open _root_.Alias29

theorem legacy_all (use : Fin 28 → Bool)
    (rows : ∀ i : Fin 28, Reentry.SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i) : Legacy use :=
  legacy_of_rows use rows

#print axioms legacy_all
end Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
