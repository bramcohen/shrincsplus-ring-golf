import Alias29Census
namespace Short2755.Primary.RootGame.Alias29.Census
open _root_.Alias29 Windows Distinct Distinct.Reweighted RateAudit Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
structure Mask (X : Type) [Fintype X] where
  a : Finset (S0 X)
  b : Finset (S1 X)
  c : Finset (S2 X)
  d : Finset S3
  ha : a.card ≤ 614407
  hb : b.card ≤ 82
  hc : c.card ≤ 2
  hd : d.card = 0
  hx : Fintype.card X = 512
namespace Mask
variable {X : Type} [Fintype X] [DecidableEq X] (m : Mask X)
def allowed := keep m.a m.b m.c m.d
def mass := _root_.Alias29.live m.a m.b m.c m.d
def weight : ℚ := m.mass / (29:ℚ)
def ticket (p : S0 X) := if p ∈ m.allowed then rawMass p else 0
theorem sumTickets : ∑ p, m.ticket p = m.mass := by
  rw [mass,_root_.Alias29.live_eq]
  apply sum_congr rfl
  intro p _
  simp only [ticket,allowed,keep,mem_filter,mem_univ,true_and,ite_not]
theorem minimum : 29*2826571050756 ≤ m.mass :=
  strong m.a m.b m.c m.d m.hx m.ha m.hb m.hc m.hd
theorem positive : (0:ℚ) < m.mass := by
  have := m.minimum
  exact_mod_cast (show 0 < m.mass by omega)
theorem limits : Zm ≤ m.weight ∧ m.weight ≤ Z := by
  have top : m.mass ≤ 29*2826625351680 := by
    rw [← m.sumTickets]
    refine (sum_le_sum (g:=rawMass) (fun i _ => ?_)).trans ?_
    · unfold ticket; split <;> omega
    · rw [raw_total,m.hx]
  unfold weight
  constructor
  · rw [le_div_iff₀ (by decide +kernel : (0:ℚ)<29)]
    exact le_trans (by decide +kernel) (Nat.cast_le.mpr m.minimum)
  · rw [div_le_iff₀ (by decide +kernel : (0:ℚ)<29)]
    exact le_trans (Nat.cast_le.mpr top) (by decide +kernel)
def law : Law (S0 X) where
  wt p := m.ticket p / (m.mass:ℚ)
  pos _ := div_nonneg (Nat.cast_nonneg _) m.positive.le
  unit := by
    rw [← sum_div, ← Nat.cast_sum, m.sumTickets, div_self m.positive.ne']
theorem exactRate (p : S0 X) (h : p ∈ m.allowed) :
    m.law.wt p = Reweighted.rate m.weight (tier p) := by
  have slot : slots (tier p) = (rawMass p:ℚ)/29 := by
    unfold tier rawMass _root_.Alias29.multiplicity
    split <;> split <;> decide +kernel
  change (m.ticket p:ℚ)/m.mass = _
  rw [ticket, if_pos h, Reweighted.rate, weight, slot, div_div_div_cancel_right₀ (by decide +kernel : (29:ℚ) ≠ 0)]
#print axioms exactRate
#print axioms limits
end Mask
end
end Short2755.Primary.RootGame.Alias29.Census
