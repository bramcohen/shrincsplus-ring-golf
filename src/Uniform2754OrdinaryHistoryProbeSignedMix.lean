import Uniform2754OrdinaryHistoryProbeSignedRecord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable [DecidableEq X]

def adjust (v : X → ℚ) (a : ℚ × ℚ) (x : X) :=
  (if x=d then a.1 else 0) + a.2*v x

def mix : List (ℚ × ℚ) → (ℕ → ℚ) → ℕ → ℚ
  | [],f,i => f i
  | a::L,f,i => a.1 * mix L f i + a.2 * mix L f (i+1)

theorem distribute (dark : hit d=∅) (v : X → ℚ) (a : ℚ × ℚ)
    (L : List (X → ℚ)) (S : Finset B) :
    eval hit (adjust d v a :: L) S =
    a.1 * eval hit L S + a.2 * eval hit (v::L) S := by
  rw [eval,eval]
  simp only [adjust,add_mul,sum_add_distrib,ite_mul,zero_mul,mul_assoc,←mul_sum]
  simp [dark]

theorem mixEval (dark : hit d=∅) (v : X → ℚ) (L : List (ℚ × ℚ))
    (K : List (X → ℚ)) (S : Finset B) (i : ℕ) :
    eval hit (L.map (adjust d v) ++ List.replicate i v ++ K) S =
    mix L (fun j => eval hit (List.replicate j v ++ K) S) i := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.cons_append,List.cons_append,distribute hit d dark,
      mix,ih,←ih (i+1),List.replicate_succ,List.append_assoc,List.append_assoc,
      List.cons_append,perm hit (middle _ _ _)]

theorem collect (dark : hit d=∅) (v : X → ℚ) (L : List (ℚ × ℚ)) (S : Finset B) :
    eval hit (L.map (adjust d v)) S =
    mix L (fun j => eval hit (List.replicate j v) S) 0 := by
  simpa using mixEval hit d dark v L [] S 0

theorem mixLe (L : List (ℚ × ℚ)) (low : ∀ a ∈ L,0 ≤ a.1 ∧ 0 ≤ a.2)
    {f g : ℕ → ℚ} (i : ℕ) (bound : ∀ j,i ≤ j → j ≤ i+L.length → f j ≤ g j) :
    mix L f i ≤ mix L g i := by
  induction L generalizing i with
  | nil => exact bound i le_rfl le_rfl
  | cons a L ih =>
    have t := low a (by simp)
    have e : ∀ b ∈ L,0 ≤ b.1 ∧ 0 ≤ b.2 := fun b hb => low b (by simp [hb])
    rw [List.length_cons] at bound
    rw [mix,mix]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih e i (fun j h k => bound j h (by omega))) t.1)
      (mul_le_mul_of_nonneg_left
      (ih e (i+1) (fun j h k => bound j (by omega) (by omega))) t.2)

#print axioms collect
#print axioms mixLe
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
