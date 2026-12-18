import HighPrice
import RootCountModel
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset FitsCert RateAudit
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def mix (a : Bad) (f : Fin 3 → ℚ) := (draw a).ev (fun p => f (cls p))
def share (a : Bad) (k : Fin 3) :=
  (Distinct.count cls (live a) k:ℚ)*rate (weight a) k

theorem groupMix (a : Bad) (f : Fin 3 → ℚ) :
    mix a f = ∑ k : Fin 3, share a k * f k := by
  have aux (k : Fin 3) : share a k * f k =
      ∑ p ∈ live a, if cls p = k then rate (weight a) k * f k else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,share,Distinct.count,mul_assoc]
  simp only [aux]
  rw [sum_comm]
  have e : mix a f = ∑ p ∈ live a, rate (weight a) (cls p)*f (cls p) := by
    rw [show live a = univ.filter (fun p => p ∈ live a) from
      (by rw [filter_mem_eq_inter,univ_inter]),sum_filter]
    unfold mix Law.ev
    apply sum_congr rfl
    intro p _
    change (if p ∈ live a then rate (weight a) (cls p) else 0) * f (cls p) = _
    rw [ite_mul,zero_mul]
  rw [e]
  apply sum_congr rfl
  intro p _
  simp

theorem shareLe (a : Bad) (k : Fin 3) : share a k ≤ Second.sh 1 k := by
  have z : (0:ℚ) < Zm := by decide +kernel
  have hw : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  unfold share rate Second.sh
  rw [←mul_div_assoc,show Second.Y 1 = Zm by rfl,Nat.cast_mul]
  apply (div_le_div_of_nonneg_left (by positivity) z hw).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (liveCounts a k).2) (by positivity)) z.le

theorem combined (r : Row) (hr : r ∈ tightTable) (a : Bad) :
    mix a (fun k => single (rate (weight a) k) (bound k) (2^40+r.cap) 0) ≤ Cap.U r := by
  let f (k : Fin 3) := (@Cap.byLoad (Cap.rowData r) k:ℚ)/2^320
  let t := @Second.last (Cap.rowData r) 1
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  refine le_trans (RootGame.mono (draw a) (g:=fun p => f (cls p)+t)
    (fun p => boundPrice r hr (cls p) hl hu)) ?_
  rw [RootGame.add,RootGame.const]
  change mix a f + t ≤ _
  rw [groupMix]
  have le := sum_le_sum (s:=univ) fun (k : Fin 3) _ =>
    mul_le_mul_of_nonneg_right (shareLe a k) (show 0 ≤ f k by unfold f; positivity)
  refine (add_le_add le (le_refl t)).trans_eq ?_
  rw [Fin.sum_univ_three]
  rfl
#print axioms combined
end
end Short2755.Primary.RootGame.HighTail
