import Uniform2754DrawScale
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows RateAudit Finset Census Batch Distinct
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
def unitCap (k : Fin 3) := (acceptance * 2^127) * Reweighted.rate Zm k
theorem cap_scale (k : Fin 3) : unitCap k = ratio * Load.unitCap k := by
  fin_cases k <;> decide +kernel

theorem odds_hi (m : Mask (Fin 512)) : odds m ≤ acceptance := by
  have h := m.limits.2
  unfold Census.Mask.weight at h
  have l := (div_le_iff₀ (by norm_num : (0:ℚ)<29)).mp h
  unfold odds
  simp only [Ticket,_root_.Alias29.U2754.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (by positivity : (0:ℚ) ≤ copies)) (by positivity)) (by positivity)) ?_
  decide +kernel

private theorem le_rate (k : Fin 3) (x y : ℚ) (e : x = Reweighted.rate y k) (h : Zm ≤ y) :
    x ≤ Reweighted.rate Zm k :=
  e.le.trans (div_le_div_of_nonneg_left (Reweighted.slotPos k) (by decide +kernel) h)
theorem pay_cap (m : Mask (Fin 512)) (j : Place) (h : j ∈ m.allowed) :
    2^127 * odds m * m.law.wt j ≤ unitCap (Census.tier j) := by
  have e : m.law.wt j ≤ Reweighted.rate Zm (Census.tier j) :=
    le_rate _ _ _ (Census.Mask.exactRate m j h) m.limits.1
  have b : 2^127 * odds m ≤ acceptance * 2^127 :=
    (mul_le_mul_of_nonneg_left (odds_hi m) (by positivity : (0:ℚ) ≤ 2^127)).trans_eq (mul_comm _ _)
  exact mul_le_mul b e (m.law.pos j) (by decide +kernel : 0 ≤ acceptance * 2^127)

theorem normalized (f : Fin 3 → Ticket → Prop) (k : Fin 3) :
    unitCap k * umean Ticket (fun x => if f k x then (1:ℚ) else 0) / ratio = External.amount f k := by
  unfold External.amount
  rw [cap_scale,mul_assoc,mul_div_cancel_left₀ _ ratio_pos.ne']
#print axioms cap_scale
#print axioms pay_cap
#print axioms normalized
end
end Short2755.Primary.RootGame.Alias29.Draw2754
