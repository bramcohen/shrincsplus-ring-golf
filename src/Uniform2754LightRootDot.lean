import Uniform2754LightRootScan

/-! UNTESTED. The samples of the initial occupancy vanish unless `g' = G' = 0` (`sample_start_zero`). Hence on the root
rows `g = G = 0` the entries `entries V l i 0 F 0 n t` vanish for `t != 0` (`entries_start_pos`) and equal the single
`feed .. n 0 0` at `t = 0` (`entries_start_first`; `h = 1` reads `G' = 1`). The inner dot sum then has one term:
`dot_start_scan : dot l (entries ..) A = sum over n <= l of feed .. n 0 0 * A n 0`. No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem accumulate_congr (f g : Nat → Nat) (n : Nat) (h : ∀ j, f j = g j) :
    WarmCore.Token.accumulate f n = WarmCore.Token.accumulate g n := by
  have e : f = g := funext h
  rw [e]

theorem sample_start_zero (r : Nat → Nat → Nat → Nat) (u q early late a b k i g F G m : Nat)
    (h : g ≠ 0 ∨ G ≠ 0 ∨ k + i = 0) :
    sample (start r u q early late) q a b k i g F G m = 0 := by
  simp only [sample, aged_start_zero r u q early late a b k i g F G h]
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(q-(k+i+g)) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

theorem entries_start_pos (r : Nat → Nat → Nat → Nat) (u q early late a b l i F n t : Nat) (ht : t ≠ 0) :
    WarmCore.Intake.entries (sample (start r u q early late) q a b) l i 0 F 0 n t = 0 := by
  unfold WarmCore.Intake.entries
  apply accumulate_eq_zero_of
  intro h
  unfold WarmCore.Intake.feed
  by_cases hc : 1 < 0 + h
  · rw [if_pos hc]
  · rw [if_neg hc,
      sample_start_zero r u q early late a b (l-n) i (0+t) F (0+h) (n-t) (Or.inl (by omega)), Nat.mul_zero]

theorem entries_start_first (r : Nat → Nat → Nat → Nat) (u q early late a b l i F n : Nat) :
    WarmCore.Intake.entries (sample (start r u q early late) q a b) l i 0 F 0 n 0 =
      WarmCore.Intake.feed (sample (start r u q early late) q a b) l i 0 F 0 n 0 0 := by
  unfold WarmCore.Intake.entries
  apply accumulate_first
  intro j hj
  unfold WarmCore.Intake.feed
  by_cases hc : 1 < 0 + j
  · rw [if_pos hc]
  · rw [if_neg hc,
      sample_start_zero r u q early late a b (l-n) i (0+0) F (0+j) (n-0) (Or.inr (Or.inl (by omega))),
      Nat.mul_zero]

theorem dot_start_scan (r : Nat → Nat → Nat → Nat) (u q early late a b l i F : Nat) (A : Sheet) :
    WarmCore.Intake.dot l (WarmCore.Intake.entries (sample (start r u q early late) q a b) l i 0 F 0) A =
      WarmCore.Token.accumulate
        (fun n => WarmCore.Intake.feed (sample (start r u q early late) q a b) l i 0 F 0 n 0 0 * A n 0)
        (l+1) := by
  unfold WarmCore.Intake.dot
  apply accumulate_congr
  intro n
  rw [accumulate_first _ _ (fun t ht => by
    rw [entries_start_pos r u q early late a b l i F n t (by omega), Nat.zero_mul]),
    entries_start_first]

#print axioms sample_start_zero
#print axioms entries_start_pos
#print axioms entries_start_first
#print axioms dot_start_scan
end WarmCore.Intake.Flow
