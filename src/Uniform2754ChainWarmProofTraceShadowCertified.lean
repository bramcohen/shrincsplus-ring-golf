import Uniform2754ChainWarmProofTraceShadowMask
import Uniform2754ChainWarmProofTraceShadowCertificate
import Uniform2754ChainWarmProofTraceShadowStream

namespace WarmCore.Intake.Shadow.Certificate
open WarmCore.Intake.Shadow.Stream
variable {S : Stream} {P Q : Pages} (h : Certificate S P Q)
  (H : S.Checked S.bankCube) (hq : S.q ≤ 28)


include H in
theorem inactive (n : ℕ) (z : Cell) (hz : ¬ active z) : S.stateAt (n+1) z = 0 := by
  rw [stateAt]
  split
  next hn =>
    rw [Cell.get, restrictW]
    split
    next hload =>
      have he := H.step n (by omega) z
      unfold Cell.get at he
      have hl : z.k+z.i > 9 := by unfold active at hz; unfold InLoad Valid at hload; omega
      rw [he, if_pos hl, Nat.cast_zero]
    · exact Nat.cast_zero
  · rfl

include H in
theorem rows_active (n : ℕ) (z : Cell) (hz : active z) :
    h.rows n z = machineRow 28 S.ratio H.one_le S.bankCube n z := by
  rw [rows, rowAt, if_pos hz]
  rfl

def rounded : RoundedTrace h.rows Slot S.q S.late
    (fun z => evalK 28 S.p S.q z.size (S.seed z)) :=
  (H.rounded hq).mask active h.rows (h.rows_active H)
    (by intro n z hz; rw [rows, rowAt, if_neg hz]) (inactive H)

include h H hq in
theorem gross {L : ℚ} (hL : 1 < L) (hlate : L ≤ S.late) (out : LinearRow Cell) :
    out.eval (S.stateAt 6) ≤ inflation L ^ 13 *
      out.eval (fun z => evalK 28 S.p S.q z.size (tableQ P (2^256) 6 z)) := by
  have hp : 0 ≤ S.p := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast S.hu.le)) (Nat.cast_nonneg _)
  exact h.upper.gross hq hp (pow_nonneg (inflation_nonneg hL) _) out
    ((h.rounded H hq).gross_six hq S.p S.seed hL hlate hp S.seed_nonneg out)

#print axioms gross
end WarmCore.Intake.Shadow.Certificate
