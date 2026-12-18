import Alias29ColumnPrepare
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

namespace Warm
variable {A : Type} [DecidableEq A] (book : List A)
/-- Retain a prefix only up to the first repeated address or unavailable input.
Both tests are independent of values assigned at this level. -/
def cut : List A → List A → List A
  | _, [] => []
  | seen, x::xs =>
    if x ∈ book ∧ x ∉ seen then x :: cut (x::seen) xs else []

theorem good (seen xs : List A) :
    (cut book seen xs).Nodup ∧ ∀ i ∈ cut book seen xs, i ∈ book ∧ i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [cut]
  | cons x xs ih =>
    rw [cut]
    split
    next h =>
      obtain ⟨hn,hi⟩ := ih (x::seen)
      constructor
      · exact List.nodup_cons.mpr ⟨fun hx => (hi _ hx).2 (List.mem_cons_self ..),hn⟩
      · intro i e
        rcases List.mem_cons.mp e with rfl|e
        · exact h
        · exact ⟨(hi _ e).1,fun z => (hi _ e).2 (List.mem_cons_of_mem _ z)⟩
    · simp

theorem keep (seen xs ys : List A) (sub : ∀ i ∈ xs, i ∈ book ∧ i ∉ seen) (nd : xs.Nodup) :
    cut book seen (xs ++ ys) = xs ++ cut book (xs.reverse ++ seen) ys := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    have h := sub x (List.mem_cons_self ..)
    rw [List.cons_append,cut,if_pos h,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    have hh := List.nodup_cons.mp nd
    exact congrArg (List.cons x) (ih (x::seen) (by
      intro i hi
      obtain ⟨a,b⟩ := sub _ (List.mem_cons_of_mem x hi)
      exact ⟨a,fun e => (List.mem_cons.mp e).elim (fun eq => hh.1 (eq ▸ hi)) b⟩) hh.2)

def requested (s : Shp) (o : Orc Node Ans s) (xs : List (Inp Node s)) : Warm s o where
  inputs := cut (exl merkleNodeOf rsd s o) [] xs
  nd := (good _ _ _).1
  sub i hi := ((good _ _ _).2 i hi).1
#print axioms keep
end Warm
end
end Alias29.Shortage
