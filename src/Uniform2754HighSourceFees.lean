import Uniform2754HighSourceAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
set_option maxHeartbeats 3000000

def baseFee (t r : ℕ) :=
  let c := (t-1)%4
  let j := t-1-c
  if r≤j-12 ∨ (r≤j-8 ∧ c≥2) then 1 else 2

def priorFee (d : ℤ) := if d.natAbs=1 then 1 else if d.natAbs=2 then 2 else 4

def outerFee (t r : ℕ) :=
  let c := (t-1)%4
  let j := t-1-c
  if r>j-8 then 8 else if r>j-12 ∧ c=0 then 4 else baseFee t r

def aliasFee (t r : ℕ) :=
  let c := (t-1)%4
  let j := t-1-c
  if r>j-8 ∨ (r>j-12 ∧ c=0) then 4 else baseFee t r

theorem ageFees {t r j h : ℕ} {d : ℤ} (lo : -4≤d) (hi : d≤4)
    (pos : 1≤r) (time : r≤t)
    (suffix : h<2^(t-r)) (last : 0<t-r → 0<h) (m : release (t-r) j h d) :
    let raw := 2^(11-(t-r+j))
    (raw ≤ baseFee t r * priorFee d ∨ (r=t ∧ d=1 ∧ j=9 ∧ raw=4 ∧ baseFee t r=2)) ∧
      (d.natAbs>2 → raw ≤ outerFee t r) ∧ (d.natAbs=2 → raw ≤ aliasFee t r) := by
  have pp : 1≤priorFee d := by unfold priorFee; split_ifs <;> decide
  have bb : 1≤baseFee t r := by unfold baseFee; dsimp; split_ifs <;> decide
  have b9 : t-r≤9 → baseFee t r = 2 := by
    intro z
    unfold baseFee
    dsimp
    rw [if_neg (by omega)]
  have o8 : t-r≤8 → outerFee t r = 8 := by
    intro z
    unfold outerFee
    dsimp
    rw [if_pos (by omega)]
  have o9 : t-r≤9 → 4≤outerFee t r ∧ 4≤aliasFee t r := by
    intro z
    unfold outerFee aliasFee
    dsimp
    split_ifs <;> omega
  have w : baseFee t r ≤ outerFee t r ∧ baseFee t r ≤ aliasFee t r := by
    unfold outerFee aliasFee baseFee
    dsimp
    split_ifs <;> omega
  dsimp
  by_cases z : t-r+j≤9
  · obtain ⟨a,b,c⟩ := releaseAge lo hi z suffix last m
    have u := b9 (by omega)
    obtain ⟨v,x⟩ := o9 (by omega)
    rw [u]
    rcases show t-r+j=8 ∨ t-r+j=9 from by omega with g|g
    · have d3 : 2<d.natAbs := by omega
      rw [g,o8 (by omega),priorFee,if_neg (by omega),if_neg (by omega)]
      norm_num
      omega
    rw [g]
    norm_num
    unfold priorFee
    split_ifs <;> omega
  have l : 2^(11-(t-r+j)) ≤ baseFee t r := by
    by_cases t10 : t-r+j=10
    · rw [t10]
      norm_num
      unfold baseFee
      dsimp
      rw [if_neg (by omega)]
    rw [show 11-(t-r+j)=0 from by omega,pow_zero]
    exact bb
  exact ⟨Or.inl (l.trans (Nat.le_mul_of_pos_right _ pp)),fun _ => l.trans w.1,fun _ => l.trans w.2⟩
#print axioms ageFees
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
