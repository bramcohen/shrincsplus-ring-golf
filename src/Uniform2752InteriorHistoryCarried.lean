import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorBandChangeCases

/-! The entering change is nonzero strictly after the first block
and up to and including the block consuming the change. The actual
branch can still be local when this interval is empty. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open InteriorFoldRecur

variable {k : Fin 3} {q : ℕ}

def pending (j t d b : ℕ) := if j/4 < b ∧ b ≤ t/4 then d else 0

theorem compulsory_code (x : Desc k q) {t : Fin 44} {l : Fin q}
    (forced : x.compulsoryArr = some (t,l))
    (lo : x.date.val < t.val) (hi : t.val ≤ x.date.val+6) (b : ℕ) :
    (change x b).val = pending x.date.val t.val (6+(t.val-x.date.val)) b := by
  simp only [change,forced,pending]
  split <;> (try split) <;> (try split) <;> first | rfl | omega

theorem released_code (x : Desc k q) {i : ℕ} (age : i ≤ 5)
    (free : x.compulsoryArr = none) (branch : x.nearCase.val = i+1) (b : ℕ) :
    (change x b).val = pending x.date.val (x.date.val+(i+1)) (i+1) b := by
  simp only [change,free,branch,pending]
  split <;> (try split) <;> (try split) <;> first | rfl | omega

theorem no_code (x : Desc k q) (plain : x.compulsoryArr = none)
    (noneFree : x.nearCase.val = 0 ∨ 6 < x.nearCase.val) (b : ℕ) :
    (change x b).val = 0 := by
  simp only [change,plain]
  split <;> (try split) <;> first | rfl | omega

theorem entering (j t d : ℕ) : pending j t d (j/4) = 0 := by simp [pending]

theorem same_block (j t d : ℕ) (localDate : j/4 = t/4) (b : ℕ) :
    pending j t d b = 0 := by
  exact if_neg (by omega)

theorem consume (j t d : ℕ) (later : j/4 < t/4) :
    pending j t d (t/4) = d ∧ pending j t d (t/4+1) = 0 := by
  exact ⟨if_pos ⟨later,Nat.le_refl _⟩,if_neg (by omega)⟩

theorem propagate (j t d b : ℕ) (after : j/4 < b) (before : b < t/4) :
    pending j t d b = d ∧ pending j t d (b+1) = d := by
  exact ⟨if_pos ⟨after,Nat.le_of_lt before⟩,if_pos ⟨by omega,before⟩⟩

theorem trace_vertex (x : Desc k q) (c : Case) (b : Fin 12) :
    let s := vert (trace c x).1 (trace c x).2 b
    s.1 = change x b.val ∧ s.2.1 = flag x b.val ∧ s.2.2.1 = x.blockCenters b := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [vert,trace,change,flag]
  · simp only [vert,Fin.cons_succ]
    exact ⟨rfl,rfl,rfl⟩

#print axioms compulsory_code
#print axioms released_code
#print axioms no_code
#print axioms entering
#print axioms same_block
#print axioms consume
#print axioms propagate
#print axioms trace_vertex
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
