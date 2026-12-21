import Uniform2754LateCensusDpStep

/-! Reading the four block indicators after a census step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace CensusDp

theorem mask_zero (f i : ℕ) : f &&& 2 ^ i = 0 ↔ f.testBit i = false := by
  constructor
  · intro h
    have e := congrArg (fun n : ℕ => n.testBit i) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases e : i = a
    · subst a
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,e]

theorem step_bit (start b t k f : ℕ) (extra fresh : Bool) (i : ℕ) :
    (stepFlags start b t k f extra fresh).testBit i = true ↔
      f.testBit i = true ∨
      (start ≤ t ∧ (extra ∨ (b ≤ t ∧ (k ≠ 0 ∨ fresh)))) ∧ blockBit b t = i := by
  unfold stepFlags
  split
  next h => simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,true_and]
  next h => simp only [h,false_and,or_false]

theorem rebate_bit (j b t f : ℕ) :
    rebated j b t f = true ↔ j ≤ t + 8 ∧ f.testBit (blockBit b t) = false := by
  simp [rebated,mask_zero]

def indicator (f i : ℕ) : ℕ := if f.testBit i then 1 else 0

theorem profile_bits (j live count f pi ph pz : ℕ) :
    let cur := if f.testBit 3 || live ≠ 0 then 1 else 0
    admitsProfile j (j/4*4) live count f pi ph pz = true ↔
      pi = count ∧
      min count (cur + indicator f 2 + (if j%4=0 then indicator f 1 else 0)) ≤ ph ∧
      ph ≤ min count (cur + indicator f 2 + indicator f 1) ∧
      pz ≤ min (if j%4=0 then indicator f 0 else 0) (count-ph) := by
  have bit (i : ℕ) : f &&& 2 ^ i ≠ 0 ↔ f.testBit i = true := by
    simp [mask_zero]
  have e : j = j/4*4 ↔ j%4 = 0 := by omega
  have b0 : f &&& 1 ≠ 0 ↔ _ := bit 0
  have b1 : f &&& 2 ≠ 0 ↔ _ := bit 1
  have b2 : f &&& 4 ≠ 0 ↔ _ := bit 2
  have b3 : f &&& 8 ≠ 0 ↔ _ := bit 3
  simp only [admitsProfile,indicator, Bool.and_eq_true,decide_eq_true_eq,b0,b1,b2,b3,e,
    Bool.decide_eq_true]
  by_cases h : j%4 = 0 <;> simp [h] <;> omega

#print axioms step_bit
#print axioms profile_bits
end CensusDp
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
