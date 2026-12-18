namespace WarmCore.Bits
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def part (p x j : Nat) := (x >>> (p*j)) % (2^p)
def scale (x m s : Nat) := (x >>> s) &&& m

theorem bit (p x j k : Nat) :
    (part p x j).testBit k = (decide (k<p) && x.testBit (p*j+k)) := by
  simp [part,Nat.testBit_shiftRight,Nat.add_comm]

theorem fixed (p x m s j : Nat) (h : part p m j = 2^(p-s)-1) :
    part p (scale x m s) j = part p x j / 2^s := by
  rw [←Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  have y := congrArg (fun n => Nat.testBit n i) h
  change (part p m j).testBit i = (2^(p-s)-1).testBit i at y
  rw [bit] at y
  simp only [bit,scale,Nat.testBit_and,Nat.testBit_shiftRight]
  rw [Nat.testBit_two_pow_sub_one] at y
  by_cases hi : i<p
  · simp only [decide_eq_true hi,Bool.true_and] at y ⊢
    rw [y]
    have h1 : (i<p-s) = (s+i<p) := propext (by omega)
    simp [h1,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Bool.and_comm]
  have hi' : ¬s+i<p := by omega
  simp [hi,hi',show ¬i+s<p by omega]

#print axioms fixed
