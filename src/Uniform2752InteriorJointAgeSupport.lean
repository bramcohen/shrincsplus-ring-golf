import Uniform2752InteriorJointAgeCharge

/-! JointAgeSupport2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandFirstTerms Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false
set_option maxHeartbeats 900000

def Offered (ds : List Change) (H : ℕ → ℚ) : Prop :=
  0 ∈ ds.map Prod.fst ∧ ∀ i < 6, H i ≠ 0 →
    i+7 ∈ ds.map Prod.fst ∧ ∀ j ≤ i, j+1 ∈ ds.map Prod.fst

private theorem sumZeros {α : Type} (l : List α) (f : α → ℚ)
    (zero : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,zero x (by simp),zero_add]
    exact ih (fun y hy => zero y (by simp [hy]))

theorem ageOffer (ds : List Change) (xs : List ℕ) (H0 : ℚ) (H : ℕ → ℚ)
    (len : xs.length ≤ 6) (ok : Offered ds H) (d : ℕ) (hd : d < 13)
    (live : ageNum xs H0 H d / 2^231 ≠ 0) : d ∈ ds.map Prod.fst := by
  cases d with
  | zero => exact ok.1
  | succ j =>
    by_contra miss
    apply live
    rw [ageNum]
    by_cases hj : j < 6
    · rw [if_pos hj]
      suffices z : payAges xs H (fun i => if j ≤ i then 2^(6-j) else 0) = 0 by
        rw [z,zero_div]
      unfold payAges
      apply sumZeros
      intro p hp
      have lt : p.2 < 6 := by
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zipIdx]
        have e : i < xs.length := by simpa using hi
        simp only [Nat.zero_add]
        omega
      by_cases e : j ≤ p.2
      · have hz : H p.2 = 0 := by
          by_contra hn
          exact miss ((ok.2 p.2 lt hn).2 j e)
        rw [hz,zero_mul]
      · simp [e]
    · have lt : j-6 < 6 := by omega
      have hz : H (j-6) = 0 := by
        by_contra hn
        have offered := (ok.2 (j-6) lt hn).1
        rw [show j-6+7 = j+1 by omega] at offered
        exact miss offered
      simp [hj,hz]

theorem ageMix {X : Type} (ds : List Change) (q n : ℕ) (menu : Menu)
    (v0 : ℕ) (xs : List ℕ)
    (row : upperRef q (menu.front.rate n menu.cap) menu.first menu.triple menu.K = v0 :: xs)
    (H0 : ℚ) (H : ℕ → ℚ) (h0 : H0 ≤ v0) (h : ∀ i < 6, H i ≤ (xs.getD i 0 : ℕ))
    (ok : Offered ds H) (v : ℕ → X → ℚ) (y : X) (pos : ∀ d, 0 ≤ v d y) :
    (∑ d ∈ Finset.range 13, v d y * (ageNum xs H0 H d / 2^231)) ≤
      mixture ds (sieveRate q menu n) (fun dv => v dv.1) y := by
  have len := sieveLength q (menu.front.rate n menu.cap) menu.first menu.triple menu.K
  rw [row,List.length_cons] at len
  exact liveMix ds q n menu _ v y pos (ageRate q n menu v0 xs row H0 H h0 h)
    (ageOffer ds xs H0 H (by split at len <;> omega) ok)

#print axioms ageOffer
#print axioms ageMix
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
