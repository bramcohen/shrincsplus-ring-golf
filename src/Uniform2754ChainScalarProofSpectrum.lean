import Uniform2754ChainScalarProofCone
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical

def asSub : M ≃ Sub where
  toFun m := univ.filter fun i => m i=true
  invFun S i := decide (i ∈ S)
  left_inv m := by funext i; simp
  right_inv S := by ext i; simp

theorem trans4 (A : Sub) (f : ℕ → ℚ) :
    (∑ B ∈ A.powerset, delta8 f B.card) = f A.card := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i A h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ B ∈ A.powerset,delta8 f (insert i B).card) =
        ∑ B ∈ A.powerset,delta8 (fun n => f (n+1)-f n) B.card := by
      apply sum_congr rfl
      intro B hb
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring

def resolution (f : M → ℕ) (z : ℕ → ℕ) :=
  ∀ g : ℕ → ℚ, (∑ m : M, (f m:ℚ)*delta8 g (degree4 m)) =
    ∑ d ∈ range 5, (z d:ℚ)*g d

theorem resolve {f} (a : Cone f) : ∃ z, resolution f z := by
  induction a with
  | atom S n =>
    refine ⟨fun d => if d=S.card then n else 0, ?_⟩
    intro g
    have h : S.card ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le
      (by simpa using (card_le_univ S)))
    rw [sum_eq_single_of_mem S.card h]
    · simp only [if_true]
      have z : (∑ m : M, (atomMass S n m:ℚ)*delta8 g (degree4 m)) =
          ∑ T : Sub, if T ⊆ S then (n:ℚ)*delta8 g T.card else 0 := by
        rw [←asSub.sum_comp]
        apply sum_congr rfl
        intro m _
        have e : asSub m ⊆ S ↔ cond S m := by simp [asSub,Finset.subset_iff,cond]
        by_cases q : cond S m
        · rw [if_pos (e.mpr q),atomMass,if_pos q]; rfl
        rw [if_neg (mt e.mp q),atomMass,if_neg q,Nat.cast_zero,zero_mul]
      rw [z,←sum_filter,show (univ.filter fun T : Sub => T ⊆ S) = S.powerset by ext; simp,←mul_sum,trans4]
    intro i _ hi
    simp [hi]
  | add _ _ ih jh =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := jh
    refine ⟨fun i => z i+w i, ?_⟩
    intro g
    simp only [Nat.cast_add,add_mul,sum_add_distrib,hz g,hw g]
#print axioms resolve
end
end Uniform2754.ChainScalarProof
