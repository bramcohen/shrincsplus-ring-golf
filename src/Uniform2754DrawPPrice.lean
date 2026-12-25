import Uniform2754DrawPScale
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Census Batch Distinct
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
open Uniform2754.Calls.DigestP (acceptance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
def unitCap (P : Point) (k : Fin 3) := (acceptance P * 2^127) * Reweighted.rate Zm k

theorem ref_cap (k : Fin 3) : Alt131.acc * 2^127 * Reweighted.rate Zm k = Load.unitCap k := by
  fin_cases k <;> decide +kernel

theorem cap_scale (P : Point) (k : Fin 3) : unitCap P k = ratio P * Load.unitCap k := by
  unfold unitCap
  rw [full_mass P, ← ref_cap k]
  ring

theorem ref_hi (m : Mask (Fin 512)) : _root_.Alias29.Digest.odds m ≤ Alt131.acc := by
  have h := m.limits.2
  unfold Census.Mask.weight at h
  have l := (div_le_iff₀ (by norm_num : (0:ℚ)<29)).mp h
  unfold _root_.Alias29.Digest.odds
  simp only [_root_.Alias29.Digest.Ticket,_root_.Alias29.Digest.Route,
    _root_.Alias29.Digest.Ranks,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l
      (by positivity : (0:ℚ) ≤ (_root_.Alias29.Digest.copies : ℚ))) (by positivity))
    (by positivity)) ?_
  decide +kernel

theorem odds_hi (P : Point) (m : Mask (Fin 512)) : odds P m ≤ acceptance P := by
  rw [odds_scale P m, full_mass P]
  exact mul_le_mul_of_nonneg_left (ref_hi m) (ratio_pos P).le

private theorem le_rate (k : Fin 3) (x y : ℚ) (e : x = Reweighted.rate y k) (h : Zm ≤ y) :
    x ≤ Reweighted.rate Zm k :=
  e.le.trans (div_le_div_of_nonneg_left (Reweighted.slotPos k) (by decide +kernel) h)
theorem pay_cap (P : Point) (m : Mask (Fin 512)) (j : Place) (h : j ∈ m.allowed) :
    2^127 * odds P m * m.law.wt j ≤ unitCap P (Census.tier j) := by
  have e : m.law.wt j ≤ Reweighted.rate Zm (Census.tier j) :=
    le_rate _ _ _ (Census.Mask.exactRate m j h) m.limits.1
  have b : 2^127 * odds P m ≤ acceptance P * 2^127 :=
    (mul_le_mul_of_nonneg_left (odds_hi P m) (by positivity : (0:ℚ) ≤ 2^127)).trans_eq (mul_comm _ _)
  exact mul_le_mul b e (m.law.pos j)
    (by unfold Uniform2754.Calls.DigestP.acceptance; positivity : 0 ≤ acceptance P * 2^127)

theorem normalized (P : Point) (f : Fin 3 → Ticket → Prop) (k : Fin 3) :
    unitCap P k * umean Ticket (fun x => if f k x then (1:ℚ) else 0) / ratio P =
      External.amount f k := by
  unfold External.amount
  rw [cap_scale P,mul_assoc,mul_div_cancel_left₀ _ (ratio_pos P).ne']
#print axioms cap_scale
#print axioms pay_cap
#print axioms normalized
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
