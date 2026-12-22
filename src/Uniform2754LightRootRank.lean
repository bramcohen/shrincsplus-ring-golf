import Uniform2754LightRootDot
import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. Rank zero of the root. `Flow.price` of the start sample is zero off the root rows (`g != 0` or `G != 0`) whenever
`Packet.fee l 0 = 0`, since every entry reads a sample at `g' >= g` and `G' >= G` where the start sample vanishes
(`entries_start_off`, `dot_start_off`, `price_start_off`); `Stream.feeZero` gives `fee l 0 = 0` for `l < 10`, which is
`rank_root_off`. On the root rows `g = G = 0` the dot has one term (`price_start_root`, `rank_root_row`). No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem entries_start_off (r : Nat → Nat → Nat → Nat) (u q early late a b l i g F G n t : Nat)
    (h : g ≠ 0 ∨ G ≠ 0) :
    WarmCore.Intake.entries (sample (start r u q early late) q a b) l i g F G n t = 0 := by
  unfold WarmCore.Intake.entries
  apply accumulate_eq_zero_of
  intro hh
  unfold WarmCore.Intake.feed
  by_cases hc : 1 < G + hh
  · rw [if_pos hc]
  · rw [if_neg hc]
    rcases h with h | h
    · rw [sample_start_zero r u q early late a b (l-n) i (g+t) F (G+hh) (n-t) (Or.inl (by omega)), Nat.mul_zero]
    · rw [sample_start_zero r u q early late a b (l-n) i (g+t) F (G+hh) (n-t) (Or.inr (Or.inl (by omega))),
        Nat.mul_zero]

theorem dot_start_off (r : Nat → Nat → Nat → Nat) (u q early late a b l i g F G : Nat) (A : Sheet)
    (h : g ≠ 0 ∨ G ≠ 0) :
    WarmCore.Intake.dot l (WarmCore.Intake.entries (sample (start r u q early late) q a b) l i g F G) A = 0 := by
  unfold WarmCore.Intake.dot
  apply accumulate_eq_zero_of
  intro n
  apply accumulate_eq_zero_of
  intro t
  rw [entries_start_off r u q early late a b l i g F G n t h, Nat.zero_mul]

theorem price_start_off (r : Nat → Nat → Nat → Nat) (u q early late a b : Nat) (B : Cube) (l i g F G : Nat)
    (h : g ≠ 0 ∨ G ≠ 0) (hf : Packet.fee l 0 = 0) :
    price (sample (start r u q early late) q a b) B l i g F G = 0 := by
  simp only [price, memo_eq]
  rw [dot_start_off r u q early late a b l i g F G (B l) h, hf]

theorem price_start_root (r : Nat → Nat → Nat → Nat) (u q early late a b : Nat) (B : Cube) (l i F : Nat) :
    price (sample (start r u q early late) q a b) B l i 0 F 0 =
      Packet.fee l (WarmCore.Token.accumulate
        (fun n => WarmCore.Intake.feed (sample (start r u q early late) q a b) l i 0 F 0 n 0 0 * B l n 0) (l+1)) := by
  simp only [price, memo_eq]
  rw [dot_start_scan r u q early late a b l i F (B l)]

#print axioms price_start_off
#print axioms price_start_root
end WarmCore.Intake.Flow

namespace WarmCore.Intake.Light
open Token

theorem rank_root_off (s : Setup) (l i g F G : Nat) (e : l < 10) (h : g ≠ 0 ∨ G ≠ 0) :
    s.rank 0 (s.state 0) l i g F G = 0 :=
  Flow.price_start_off digit s.u s.q s.early s.late (Setup.age s.u 0).1 (Setup.age s.u 0).2
    (pairs (s.stage 0)) l i g F G h (Stream.feeZero l e)

theorem rank_root_row (s : Setup) (l i F : Nat) :
    s.rank 0 (s.state 0) l i 0 F 0 =
      Packet.fee l (WarmCore.Token.accumulate (fun n => WarmCore.Intake.feed
        (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0 n 0 0 *
          pairs (s.stage 0) l n 0) (l+1)) :=
  Flow.price_start_root digit s.u s.q s.early s.late (Setup.age s.u 0).1 (Setup.age s.u 0).2
    (pairs (s.stage 0)) l i F

#print axioms rank_root_off
#print axioms rank_root_row
end WarmCore.Intake.Light
