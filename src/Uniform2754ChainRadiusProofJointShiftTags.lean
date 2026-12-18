import Uniform2754ChainRadiusProofJointShiftAdd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000



def modeWord (u b k : ℕ) (n : Bool → ℕ) (i j : Bool) (s : ℕ) (h : Bool) (t : Fin 4) :=
  ∑ d : Mask, if pending d = h ∧ paid j d = true then
    let m := needMask i d
    portion m (unitCoeff u b k n m false d s) (unitCoeff u b k n m true d s)
      (fun r => if r=t.val then 1 else 0)
    else 0

theorem portionSum (m : Mask) (P T : ℕ) (f : ℕ → ℕ) :
    (∑ t : Fin 4,portion m P T (fun r => if r=t.val then 1 else 0)*f t.val) =
      portion m P T f := by
  by_cases h : m.Nonempty <;> simp [Fin.sum_univ_four,portion,h,add_comm]

theorem modeSum (u b k : ℕ) (n : Bool → ℕ) (i j : Bool) (s : ℕ) (F : Bool → ℕ → ℕ) :
    (∑ h : Bool, ∑ t : Fin 4, modeWord u b k n i j s h t * F h t.val) =
      ∑ d : Mask,
        let m := needMask i d
        portion m (unitCoeff u b k n m false d s) (unitCoeff u b k n m true d s)
          (fun r => if paid j d then F (pending d) r else 0) := by
  simp only [modeWord,sum_mul]
  have swap (f : Fin 4 → Mask → ℕ) : (∑ t, ∑ d,f t d) = ∑ d,∑ t,f t d := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases a : paid j d = true
  · cases e : pending d <;> by_cases hm : (needMask i d).Nonempty <;>
      simp [e,a,Fin.sum_univ_four,portion,hm,add_comm]
  simp [a,portion]

theorem rankFold (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Kernel) :
    sharedAmount u b q w i j n (selectPaid F) =
      ∑ s ∈ range (populationSize w.k n+1), ∑ h : Bool, ∑ t : Fin 4,
        modeWord u b w.k n i j s h t *
          F h true (fullStep w q (populationSize w.k n) s t.val) := by
  unfold sharedAmount endAmount
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  exact (modeSum u b w.k n i j s (fun h t => F h true
    (fullStep w q (populationSize w.k n) s t))).symm
#print axioms rankFold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
