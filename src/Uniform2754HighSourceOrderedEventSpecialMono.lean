import Uniform2754HighSourceOrderedEventSpecialTab
/-!
Monotonicity of `TabOK` in the constants (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`tabOK_mono` : a table that satisfies `TabOK` for the constants `aN, bN, ppN` also satisfies it (with the same root factors) for any
smaller constants `aN' <= aN`, `bN' <= bN`, `ppN' <= ppN` (dates `<= 45`).  This lets one table serve the rows `u = 16` and `u = 64`
of the same `q` and type.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem kS'_mono (D : ℕ) {P P' : ℕ} (h : P ≤ P') (nx : ℕ → Bool → ℕ) (d : ℕ) (c : Bool) :
    kS' D P nx d c ≤ kS' D P' nx d c := by
  unfold kS'
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem kS_mono (D : ℕ) {ppN ppN' : ℕ → ℕ} (tab : ℕ → ℕ → Bool → ℕ) {t : ℕ} (h : ppN' t ≤ ppN t)
    (d : ℕ) (c : Bool) : kS D ppN' tab t d c ≤ kS D ppN tab t d c :=
  kS'_mono D h _ d c

theorem tabOK_mono {D : ℕ} {tab : ℕ → ℕ → Bool → ℕ} {aN bN ppN GamN aN' bN' ppN' : ℕ → ℕ}
    (hT : TabOK D tab aN bN ppN GamN)
    (ha : ∀ t, t ≤ 45 → aN' t ≤ aN t) (hb : ∀ t, t ≤ 45 → bN' t ≤ bN t)
    (hp : ∀ t, t ≤ 45 → ppN' t ≤ ppN t) :
    TabOK D tab aN' bN' ppN' GamN where
  hD := hT.hD
  hA := fun t ht d hd e c => le_trans (kS_mono D tab (hp t ht) d c) (hT.hA t ht d hd e c)
  hB := fun t ht1 ht e => le_trans (Nat.add_le_add_left (ha t ht) _) (hT.hB t ht1 ht e)
  hC := fun t ht1 ht d hd e c h =>
    le_trans (Nat.mul_le_mul (Nat.add_le_add_left (hb t ht) _) (kS_mono D tab (hp t ht) d c))
      (hT.hC t ht1 ht d hd e c h)
  hG := fun t ht1 ht e c => le_trans (kS_mono D tab (hp t ht) _ c) (hT.hG t ht1 ht e c)
  hG1 := hT.hG1
  hEnd := hT.hEnd

#print axioms tabOK_mono
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
