import Uniform2754IncompleteSideFlagPrice

namespace Uniform2754.SideEval.Wide.Four.Spec
open Finset Alias29.Radix
set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

def sourceRate (s : Spec) (b : ℕ) :=
  ((s.p * max b 24 <<< 23) + 1000*b - 1)/(1000*b)

def source (s : Spec) (b v : ℕ) :=
  roundUp 128 ((s.n-b)*4) 88 23 (s.sourceRate b * v) <<< (512*b)

noncomputable def sourcePrice (s : Spec) (b : ℕ) :=
  s.price * ((max b 24 : ℕ) : ℚ) / b

variable {s : Spec} {b v y k : ℕ}

theorem rateSmall (g : s.Valid) (pos : 0 < b) : s.sourceRate b ≤ 2^23 := by
  have hp : s.p ≤ 12 := g.grid.price
  have bound := Nat.mul_le_mul_right (max b 24) hp
  rw [sourceRate,Nat.shiftLeft_eq,←Nat.mul_assoc s.p (max b 24)]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

theorem rateBound (s : Spec) (pos : 0 < b) :
    s.sourcePrice b * 2^23 ≤ (s.sourceRate b : ℚ) := by
  have h : s.p * max b 24 * 2^23 ≤ s.sourceRate b * (1000*b) := by
    rw [Nat.mul_comm (s.sourceRate b),sourceRate,Nat.shiftLeft_eq,←Nat.mul_assoc s.p (max b 24)]
    let u := s.p * max b 24 * 2^23 + 1000*b - 1
    have rem := Nat.mod_lt u (show 0 < 1000*b by omega)
    have eq := Nat.mod_add_div u (1000*b)
    unfold u at rem eq
    omega
  have le : (s.p:ℚ) * (max b 24:ℕ) * 2^23 ≤ (s.sourceRate b:ℚ) * (1000*b) := by
    exact_mod_cast h
  unfold sourcePrice price
  field_simp
  linarith

def sourceValue (s : Spec) (b v i : ℕ) :=
  (s.sourceRate b * digit 128 i v + (2^23-1))/2^23

theorem sourceEq (g : s.Valid) (pos : 0 < b) (ok : s.batch.fits b v = true) :
    s.source b v = vec 128 ((s.n-b)*4) (s.sourceValue b v) <<< ((b*4)*128) ∧
    ∀ i, s.sourceValue b v i < 2^88 := by
  obtain ⟨lim,bd⟩ := (guardIff (by decide : 0 < 128) (by decide : 78 ≤ 128)).mp
    (show guard 128 ((s.n-b)*4) 78 v = true from ok)
  have small (i) : s.sourceRate b * digit 128 i v + (2^23-1) < 2^(88+23) := by
    have := Nat.mul_le_mul (rateSmall g pos) (bd i).le
    omega
  constructor
  · have eq := (vecDigit 128 ((s.n-b)*4) v).trans (Nat.mod_eq_of_lt lim)
    unfold source
    conv_lhs => rw [←eq]
    rw [times,roundUpEq (by decide) (by decide) (fun i _ => small i),
      show 512*b = b*4*128 by omega]
    rfl
  intro i
  rw [sourceValue,Nat.div_lt_iff_lt_mul (by decide),←pow_add]
  exact small i

theorem sourceBelow (g : s.Valid) (pos : 0 < b) (ok : s.batch.fits b v = true) :
    Below 128 (2^88) (s.source b v) := by
  obtain ⟨eq,small⟩ := sourceEq g pos ok
  intro i
  rw [eq,shiftDigit]
  split
  · exact vecBelow (by decide) (fun j _ => small j) _
  decide

theorem sourcePays (g : s.Valid) (pos : 0 < b) (lo : b ≤ y) (hy : y ≤ s.last)
    (hk : k < 4) (ok : s.batch.fits b v = true) :
    s.sourcePrice b * digit 128 ((y-b)*4+k) v ≤ (digit 128 (y*4+k) (s.source b v) : ℚ) := by
  obtain ⟨eq,small⟩ := sourceEq g pos ok
  rw [eq,shiftDigit,if_pos (by omega),show y*4+k-b*4 = (y-b)*4+k by omega,
    digitVec (fun i _ => (small i).trans (by decide)) (by unfold n; omega)]
  let i := (y-b)*4+k
  have le : s.sourceRate b * digit 128 i v ≤ s.sourceValue b v i * 2^23 := by
    unfold sourceValue
    omega
  have h : (s.sourceRate b : ℚ) * digit 128 i v ≤ (s.sourceValue b v i : ℚ) * 2^23 := by
    exact_mod_cast le
  have f := mul_le_mul_of_nonneg_right (rateBound s pos)
    (Nat.cast_nonneg (α := ℚ) (digit 128 i v))
  change s.sourcePrice b * digit 128 i v ≤ (s.sourceValue b v i:ℚ)
  linarith only [h,f]

theorem digitSum {α : Type} (T : Finset α) (f : α → ℕ) (i : ℕ)
    (size : T.card ≤ 10) (small : ∀ a ∈ T, Below 128 (2^88) (f a)) :
    digit 128 i (∑ a ∈ T, f a) = ∑ a ∈ T, digit 128 i (f a) := by
  classical
  induction T using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha] at size
    have rest (j) := ih j (by omega) (fun b hb => small b (mem_insert_of_mem hb))
    have bd (j) : (∑ b ∈ T, digit 128 j (f b)) ≤ T.card * 2^88 :=
      calc
        _ ≤ ∑ _ ∈ T, (2:ℕ)^88 :=
          sum_le_sum fun b hb => (small b (mem_insert_of_mem hb) j).le
        _ = _ := by simp
    rw [sum_insert ha,sum_insert ha,digitAdd,rest]
    intro j
    rw [rest]
    have := bd j
    have := small a (mem_insert_self _ _) j
    omega

def sourceSum (s : Spec) (gap : ℕ) (sample : ℕ → Frame) : ℕ → ℕ
  | 0 => 0
  | j+1 => sourceSum s gap sample j +
      s.source (2^(j+1)) (2^76 + tally (gap+1) (sample (j+1)).1)

def sourceAt (s : Spec) (gap j : ℕ) :=
  s.source (2^(j+1)) ((s.lane gap 0 0).vector (2^(j+1)) (gap+1))

theorem sourceSumEq (s : Spec) (gap d : ℕ) (sample : ℕ → Frame)
    (checked : ∀ j, 1 ≤ j → j ≤ d →
      Snapshot s.cost s.batch.fits (2^76) 512 gap s.last (2^j) (sample j)) :
    s.sourceSum gap sample d = ∑ j ∈ range d, s.sourceAt gap j := by
  induction d with
  | zero => simp [sourceSum]
  | succ j ih =>
    rw [sourceSum,sum_range_succ,ih (fun i lo hi => checked _ lo (by omega)),
      (checked (j+1) (by omega) le_rfl).read]
    rfl

#print axioms digitSum
#print axioms sourceSumEq
#print axioms sourcePays
#print axioms sourceBelow
end Uniform2754.SideEval.Wide.Four.Spec
