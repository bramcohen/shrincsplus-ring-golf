import Uniform2754HighSourceOrderedEventOrdForestTable
import Uniform2754HighSourceOrderedEventOrdLocalSlice

/-! Use a local first-moment certificate as the background of a slice plan. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
noncomputable section
local notation "C" => ZMod 2049

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site}
  {u M : Field} {N n : ℕ} {k v : ℚ} {env : C → ℚ} {B kapt : ℝ}

theorem Upper.localBackground
    (H : Upper roots (bearing q r F roots b (table q r F roots a b N)) u M n)
    (hr : RatesOK q r F) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hB : 0 ≤ B) (hk : 0 ≤ kapt) (hv : kapt ≤ (v : ℝ))
    (bound : ∀ z, u n z * incoming (M n) z * B * kapt ≤ (env (cc z) : ℝ)) :
    Date.Local.Background v env kapt B (background q r F roots a b N (n+1)) := by
  have h := H.envelope (bearing_nonneg hr hb (table_nonneg hr ha hb N)) hB hk bound
  exact ⟨hk, hv, fun z => (h z).1, fun z => (h z).2⟩

theorem Upper.sliceStep
    (H : Upper roots (bearing q r F roots b (table q r F roots a b N)) u M n)
    (hr : RatesOK q r F) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hB : 0 ≤ B) (hk : 0 ≤ kapt) (hv : kapt ≤ (v : ℝ))
    (bound : ∀ z, u n z * incoming (M n) z * B * kapt ≤ (env (cc z) : ℝ))
    (h0 : 0 ≤ k) (p t : C) (hR : (kids (roots n)).image cc ⊆ Date.pair (2*p-2))
    (hf : Date.Aligned (2*p-2) t) (plan : Date.Local.Plan k v env (2*p-2) t) :
    SliceStep 6 (k:ℝ) kapt 6 (↑(8628 / 100000 : ℚ)) B
      (window (p+1023) 4) (window (t+1023) 4)
      (background q r F roots a b N (n+1)) (kids (roots n)) curRS nxtRS :=
  sliceStep_K0_local h0 (H.localBackground hr ha hb hB hk hv bound) p t hR hf plan

#print axioms Upper.localBackground
#print axioms Upper.sliceStep
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
