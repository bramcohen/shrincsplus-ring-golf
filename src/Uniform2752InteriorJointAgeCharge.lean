import Uniform2752InteriorJointLiveMix
import Uniform2752InteriorBandMixShape

/-! JointAgeCharge2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandFirstTerms Uniform2752InteriorBandSieveUpperRef
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def payAges (xs : List ℕ) (H : ℕ → ℚ) (f : ℕ → ℕ) :=
  (xs.zipIdx.map fun p => H p.2 * (f p.2 : ℚ)).sum

private theorem agesLe (xs : List ℕ) (H : ℕ → ℚ) (f : ℕ → ℕ)
    (h : ∀ i < 6, H i ≤ (xs.getD i 0 : ℕ)) (len : xs.length ≤ 6) :
    payAges xs H f ≤ ((xs.zipIdx.map fun p => p.1 * f p.2).sum : ℕ) := by
  have each (p : ℕ × ℕ) (hp : p ∈ xs.zipIdx) : H p.2 ≤ (p.1 : ℚ) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have lt : i < xs.length := by simpa using hi
    simpa [List.getElem_zipIdx,List.getD,List.getElem?_eq_getElem lt] using h i (by omega)
  unfold payAges
  generalize xs.zipIdx = l at each ⊢
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (each p (by simp)) (Nat.cast_nonneg _))
      (ih (fun q hq => each q (by simp [hq])))

def ageNum (xs : List ℕ) (H0 : ℚ) (H : ℕ → ℚ) : ℕ → ℚ
  | 0 => H0*128 + payAges xs H (fun i => 2^(5-i))
  | j+1 =>
    if j < 6 then payAges xs H (fun i => if j ≤ i then 2^(6-j) else 0)
    else if j < 12 then H (j-6) * ((2^(5-(j-6)) : ℕ) : ℚ) else 0

theorem ageLe (v0 : ℕ) (xs : List ℕ) (H0 : ℚ) (H : ℕ → ℚ)
    (h0 : H0 ≤ v0) (h : ∀ i < 6, H i ≤ (xs.getD i 0 : ℕ))
    (len : xs.length ≤ 6) (d : ℕ) :
    ageNum xs H0 H d ≤ (((wmix (v0::xs)).getD []).getD d 0 : ℕ) := by
  have ok := exact_mix v0 xs len
  obtain ⟨a,l,e,_,_,zero,other⟩ := mix_shape ok
  obtain ⟨ea,el⟩ := List.cons.inj e
  subst a
  subst l
  rw [ok,Option.getD_some]
  cases d with
  | zero =>
    rw [zero,unchanged,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ageNum]
    exact add_le_add (mul_le_mul_of_nonneg_right h0 (by positivity))
      (agesLe xs H (fun i => 2^(5-i)) h len)
  | succ j =>
    rw [ageNum]
    split
    · rename_i hj
      rw [(other j hj).1]
      have e := agesLe xs H (fun i => if j ≤ i then 2^(6-j) else 0) h len
      simpa only [released,mul_ite,mul_zero] using e
    · split
      · rename_i hj
        have lt : j-6 < 6 := by omega
        have e := (other (j-6) lt).2
        rw [show j-6+7 = j+1 by omega] at e
        rw [e,compulsory,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (h _ lt) (Nat.cast_nonneg _)
      · exact Nat.cast_nonneg _

theorem ageRate (q n : ℕ) (menu : Menu) (v0 : ℕ) (xs : List ℕ)
    (row : upperRef q (menu.front.rate n menu.cap) menu.first menu.triple menu.K = v0 :: xs)
    (H0 : ℚ) (H : ℕ → ℚ) (h0 : H0 ≤ v0) (h : ∀ i < 6, H i ≤ (xs.getD i 0 : ℕ))
    (d : ℕ) : ageNum xs H0 H d / 2^231 ≤ sieveRate q menu n d := by
  have len := sieveLength q (menu.front.rate n menu.cap) menu.first menu.triple menu.K
  rw [row,List.length_cons] at len
  unfold sieveRate
  simp only [row]
  exact div_le_div_of_nonneg_right (ageLe v0 xs H0 H h0 h (by split at len <;> omega) d)
    (by positivity)

#print axioms ageLe
#print axioms ageRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
