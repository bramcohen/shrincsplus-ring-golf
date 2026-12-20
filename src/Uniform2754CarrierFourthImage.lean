import Uniform2754CarrierFourthSlice

/-! Transport an incoming group through a single physical block. The
outgoing polynomial counts reuse in the last block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial Moments
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def output (Z : Finset Census) (T : Table) : ℚ[X] :=
  ∑ p ∈ Z, C (T p) * two p 0

def incoming (T : Table) (i h lo hi t : ℕ) :=
  column (TwoPool.project (states i h lo hi) T) t

theorem image (T : Table) (w : Block) (valid : w.valid) (i h lo hi k u a b : ℕ) :
    output (states k u a b) (blockImage (states i h lo hi) T w) =
      ∑ t ∈ range (h+1),
        C (route w i h k u (fun m => a ≤ m ∧ m ≤ b) t * (t.factorial : ℚ)) *
          (1+X)^(w.marks-w.early) * incoming T i h lo hi t := by
  let _ : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  apply Polynomial.funext
  intro y
  have shape : ∀ p ∈ states i h lo hi, p.centers=i ∧ p.a+demand p=h := by
    intro p hp
    obtain ⟨hc,hl,_⟩ := (mem_states i h lo hi p).mp hp
    unfold Census.load at hl
    exact ⟨hc,by unfold demand; omega⟩
  have lim : ∀ p ∈ states i h lo hi, demand p ≤ h := by
    intro p hp
    have g := (shape p hp).2
    omega
  have e := image_eval (states i h lo hi) T w valid i h k u
    (fun m => a ≤ m ∧ m ≤ b) shape (states k u a b) (mem_states k u a b) y
  rw [← aggregate _ _ _ _ _ h lim] at e
  rw [output,eval_finsetSum,eval_finsetSum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun p hp => ?_
    rw [if_pos ((mem_states k u a b p).mp hp).2.1,eval_mul,eval_C,one_eval]
  · refine sum_congr rfl fun t _ => ?_
    rw [eval_mul,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,incoming,project_eval]
    ring

#print axioms image
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
