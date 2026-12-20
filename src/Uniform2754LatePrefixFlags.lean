import Uniform2754LatePrefixStep

/-! Track block flags by witnesses, and translate their final bounds
through the two truncations used in packing a profile. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def slot (r : Row) (t : ℕ) := (t + 12 - r.block) / 4

def signal (r : Row) (t : ℕ) (s : State) (v : Move) :=
  r.start ≤ t ∧ (v.extra = true ∨ (r.block ≤ t ∧ (s.center ≠ 0 ∨ v.fresh = true)))

theorem flag_update (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) (i : ℕ) :
    (target r t s m v).flags.testBit i = true ↔
      s.flags.testBit i = true ∨ (signal r t s v ∧ slot r t = i) := by
  simp only [target]
  split
  · rename_i h
    have ok : signal r t s v := by simpa [signal] using h
    simp [flag,Nat.testBit_two_pow,slot,ok]
  · rename_i h
    have no : ¬signal r t s v := by simpa [signal] using h
    simp [no]

theorem slot_eq (r : Row) {t u : ℕ} (ht : r.start ≤ t) (hu : r.start ≤ u) :
    slot r t = slot r u ↔ t / 4 = u / 4 := by
  unfold slot
  unfold Row.start at ht hu
  unfold Row.block at *
  split at ht <;> split at hu <;> omega

theorem slot_late (r : Row) {t : ℕ} (lt : t ≤ r.last) (late : r.last ≤ t+8) :
    r.start ≤ t ∧ (slot r t = 3 ↔ r.block ≤ t) ∧ slot r t ≤ 3 := by
  unfold slot Row.start Row.block
  split <;> omega

theorem compatible_pack (r : Row) (s : State) (n recent x y z w : ℕ)
    (count : recent = s.count) (bound : recent ≤ n)
    (now : x = (s.flags.testBit 3 || s.center != 0).toNat)
    (prev : y = (s.flags.testBit 2).toNat)
    (older : z ≤ (s.flags.testBit 1).toNat)
    (aligned : r.last = r.block → z = (s.flags.testBit 1).toNat)
    (oldest : w ≤ (r.last%4 == 0 && s.flags.testBit 0).toNat) :
    let a := min n recent
    let h := min a (x+y+z)
    compatible r s a h (min (a-h) w) = true := by
  rw [now,prev]
  simp only [compatible, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  split <;> omega

#print axioms flag_update
#print axioms compatible_pack
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
