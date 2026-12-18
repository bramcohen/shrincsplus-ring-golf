import Alias29Mass
import Alias29Link
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {X I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype K]
def price (r : Row) (t : Fin 3) (j : Fin 28) : ℚ := npos t * bound r t (j.val+1)
theorem pricePos (r : Row) (t : Fin 3) (j : Fin 28) : 0 ≤ price r t j := by
  unfold price bound
  positivity

theorem average (r : Row) (hr : r ∈ tightTable) (ν : Law K) (m : K → Mask X)
    (μ : Law I) (v : S0 X → I → ℚ) (f : Fin 3 → ℕ → ℚ)
    (hf : ∀ t, Good (f t)) (h0 : ∀ t, f t 0 = 0)
    (marginal : ∀ j, μ.ev (v j) = ν.ev fun k => roll (m k).law
      (fun u => masked tier (fun l => (m l).allowed) f k j (u j)) (2^40+r.cap) (fun _ => 0)) :
    (∑ j, μ.ev (v j)) ≤ ∑ t, ∑ i : Fin 28, price r t i * f t (i.val+1) := by
  let liveSet := fun k => (m k).allowed
  have h (j : S0 X) : μ.ev (v j) = ν.ev (fun k =>
      single (Reweighted.rate (m k).weight (tier j)) (masked tier liveSet f k j) (2^40+r.cap) 0) := by
    rw [marginal]
    congr 1
    funext k
    rw [first]
    by_cases hj : j ∈ (m k).allowed
    · rw [(m k).exactRate j hj]
    · simp [masked,liveSet,hj,empty]
  rw [sum_congr rfl (fun j _ => h j), ← RootGame.interchange]
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  change Distinct.total _ (fun k j => Reweighted.rate (m k).weight (tier j))
    (masked tier liveSet f) k ≤ _
  rw [Reweighted.group]
  apply sum_le_sum
  intro t _
  obtain ⟨hl,hu⟩ := (m k).limits
  have a := singlePrice r hr t hl hu (f t) (hf t) (h0 t)
  have b : (Distinct.count tier (liveSet k) t:ℚ) ≤ npos t := by
    exact Nat.cast_le.mpr (census t _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd).2
  refine (mul_le_mul b a (Distinct.pos (Reweighted.control hl hu t).1 (hf t) _ _) (by positivity)).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  simp only [price, mul_assoc]
#print axioms average
end
end Short2755.Primary.RootGame.Alias29.Load
