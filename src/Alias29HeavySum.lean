import Alias29Heavy
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Finset RateAudit Census _root_.Alias29
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
def unitCap (t : Fin 3) := scale * Reweighted.rate Zm t
theorem capPos (t : Fin 3) : 0 ≤ unitCap t := by fin_cases t <;> decide +kernel
theorem allCaps : (∑ t : Fin 3, (npos t:ℚ)*unitCap t) * remainder ≤ 2/10^16 := by
  rw [Fin.sum_univ_three]
  decide +kernel
structure Charges where
  f : Fin 3 → ℕ → ℚ
  nn : ∀ t j, 0 ≤ f t j
  low : ∀ t j, j ≤ 28 → f t j = 0
  high : ∀ t j, 98 < j → f t j ≤ unitCap t
namespace Charges
variable (c : Charges)
def pooledCost := ∑ t : Fin 3, (npos t:ℚ)*unscaled (c.f t) t
variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K]
variable (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
include h hw
theorem atMask (m : Mask X) (t : Fin 3) :
    (Distinct.count tier m.allowed t:ℚ) * single (Reweighted.rate m.weight t) (c.f t) (2^40+w.cap) 0 ≤
      r*r*((npos t:ℚ)*unscaled (c.f t) t) + (npos t:ℚ)*unitCap t*remainder := by
  obtain ⟨hl,hu⟩ := m.limits
  have a := heavySingle w r h hw t m.weight hl hu (c.f t) (c.nn t) (c.low t)
    _ (capPos t) (c.high t)
  rw [mul_div_assoc] at a
  have b := a.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (tailBound w hw t _ hl hu) (capPos t)) _)
  have p := (Reweighted.control hl hu t).1
  have z : 0 ≤ single (Reweighted.rate m.weight t) (c.f t) (2^40+w.cap) 0 := by
    have u := singleMono _ p (f:=fun _ => 0) (c.nn t) (2^40+w.cap) 0
    simpa [Distinct.empty] using u
  have l : (Distinct.count tier m.allowed t:ℚ) ≤ npos t :=
    Nat.cast_le.mpr (census t _ _ _ _ m.hx m.ha m.hb m.hc m.hd).2
  exact (mul_le_mul l b z (Nat.cast_nonneg _)).trans_eq (by ring)

theorem total (ν : Law K) (m : K → Mask X) :
    ν.ev (Distinct.total (2^40+w.cap) (fun k j => Reweighted.rate (m k).weight (tier j))
      (masked tier (fun k => (m k).allowed) c.f)) ≤ r*r*c.pooledCost + 2/10^16 := by
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  rw [Reweighted.group]
  refine (sum_le_sum (fun t _ => c.atMask w r h hw (m k) t)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add_right allCaps _
#print axioms total
end Charges
end
end Short2755.Primary.RootGame.Alias29.Load
