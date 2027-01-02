import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
set_option maxHeartbeats 3000000
section
/-- The released interval starts at d L and has L sites.
The marker interval is closed from 1024+H-I through 1024+H. -/
def meets (d L I H : ℤ) :=
  ∃ x y : ℤ, d*L ≤ x ∧ x < d*L+L ∧ 1024+H-I ≤ y ∧ y ≤ 1024+H ∧
    x % 2049 = y % 2049

theorem shortOverlap {d L I H : ℤ} (lo : -4≤d) (hi : d≤4) (p : 0<L)
    (b : L≤512) (ip : 1≤I) (hp : 0≤H) (top : H+I≤L) (m : meets d L I H) :
    128 < L ∧ (d.natAbs≤2 → 256 < L) ∧ (d.natAbs≤1 → d=1 ∧ H<I ∧ 256 < L) := by
  obtain ⟨x,y,a,c,e,f,g⟩ := m
  have near : 1024-L ≤ y ∧ y < 1024+L := by omega
  have outside : x < L-1025 ∨ 1024-L ≤ x := by
    by_contra! t
    have w : (x+2049)%2049 = x%2049 := by omega
    omega
  have b₁ := mul_le_mul_of_nonneg_right lo p.le
  have b₂ := mul_le_mul_of_nonneg_right hi p.le
  refine ⟨by omega,?_,?_⟩
  · intro h
    have z := mul_le_mul_of_nonneg_right (show -2≤d by omega) p.le
    have w := mul_le_mul_of_nonneg_right (show d≤2 by omega) p.le
    omega
  intro h
  have z := mul_le_mul_of_nonneg_right (show -1≤d by omega) p.le
  have w := mul_le_mul_of_nonneg_right (show d≤1 by omega) p.le
  have r : x = y := by omega
  have dd : d=1 := by
    by_contra t
    have q := mul_le_mul_of_nonneg_right (show d≤0 by omega) p.le
    omega
  omega

def release (a j h : ℕ) (d : ℤ) :=
  meets d (2^(a+j)) (2^j) ((h:ℤ)*2^j)

theorem releaseAge {a j h : ℕ} {d : ℤ} (lo : -4≤d) (hi : d≤4)
    (small : a+j≤9) (suffix : h<2^a) (last : 0<a → 0<h) (m : release a j h d) :
    8≤a+j ∧ (d.natAbs≤2 → 9≤a+j) ∧ (d.natAbs≤1 → d=1 ∧ a=0 ∧ j=9) := by
  have top : (h:ℤ)*2^j + 2^j ≤ 2^(a+j) := by
    rw [pow_add,←add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.succ_le_of_lt suffix
  have bd (r : ℕ) (u : a+j≤r) : (2:ℤ)^(a+j) ≤ 2^r := pow_le_pow_right₀ (by norm_num) u
  obtain ⟨f,g,v⟩ := shortOverlap lo hi (by positivity) (bd 9 small) (one_le_pow₀ (by norm_num))
    (by positivity) top m
  have u (h₂ : d.natAbs ≤ 2) : 9 ≤ a+j := by
    by_contra! z
    have t := bd 8 (by omega)
    have w := g h₂
    norm_num at t
    omega
  refine ⟨?_,u,?_⟩
  · by_contra! z
    have t := bd 7 (by omega)
    norm_num at t
    omega
  intro h₁
  obtain ⟨dd,low,_⟩ := v h₁
  have e := u (by omega)
  have zero : a=0 := by
    by_contra z
    have r := mul_le_mul_of_nonneg_right (show (1:ℤ)≤h by exact_mod_cast last (by omega)) (show (0:ℤ)≤2^j by positivity)
    omega
  exact ⟨dd,zero,by omega⟩
#print axioms releaseAge
end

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
