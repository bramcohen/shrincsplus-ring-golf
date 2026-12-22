import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. At stage three and beyond the age coordinate is itself clipped. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem age_slot_off (s : Setup) (n k i g c F G C : Nat) (hn : 1 < n) (hc : 9 < c) :
    s.state (n+1) k i g c F G C = 0 := by
  have skip : gone n g c = true := by
    simp [gone, show n ≠ 0 by omega, hn, hc]
  rw [Setup.state]
  unfold clip
  split
  · rfl
  rename_i hk
  unfold Flow.trim read
  rw [valueZero (support s n g c skip) s n (k+i) G C (by omega)]
  simp [Bits.part]

theorem capAge (f : Nat → Nat) (m : Nat) (off : ∀ j, 9 < j → f j = 0) :
    accumulate f (min m 10) = accumulate f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases low : m < 10
    · rw [Nat.min_eq_left (by omega : m+1 ≤ 10)]
    · rw [Nat.min_eq_right (by omega : 10 ≤ m)] at ih
      rw [Nat.min_eq_right (by omega : 10 ≤ m+1), ih, accumulate, off m (by omega), Nat.add_zero]

def tenAge (W : Occupancy) (q a b R k i g F G : Nat) :=
  accumulate (fun c => accumulate (fun C =>
    Sparse.times (W k i g c F G C) fun _ => a^c *
      ((1+4*R)^C * ((1+2*R)^(c-C) * (a+b*R)^(q-(k+i+g+c)))))
    (min c 1+1)) (min (q-(k+i+g)+1) 10)

theorem tenAge_eq (s : Setup) (n : Nat) (hn : 1 < n) (q a b R : Nat) :
    tenAge (s.state (n+1)) q a b R = Sparse.fold (s.state (n+1)) q a b R := by
  funext k i g F G
  unfold tenAge Sparse.fold
  apply capAge
  intro j hj
  apply accZero
  intro C
  rw [age_slot_off s n k i g j F G C hn hj, Sparse.times_eq, Nat.zero_mul]

#print axioms tenAge_eq
end WarmCore.Intake.Light.Stream
