import Uniform2754HighSourceOrderedEventOrdEarlyRefs
import Uniform2754HighSourceOrderedEventOrdEarlyOrder

/-! At flagged dates, precisely the rows with an empty path within
their arm come from a root. A used flagged row must respect priority
whenever any such direct occurrence is available. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def direct (R : ℕ → Slice) (a : Ref) :=
  10 ≤ a.t → (a.path = [] ↔ a.parent ∈ R a.t) ∧ a.child ∈ kids {a.parent}

theorem tree_direct {R : ℕ → Slice} {W : Finset Pin} {n t i : ℕ} {x c : Site} {p : List Bool}
    (h : direct R ⟨i,p,t,x,c⟩) :
    ∀ a ∈ tree R W i n t x c p, direct R a := by
  induction n generalizing t x c p with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree]
    split
    next hr =>
      intro a ha
      rw [Shape.retained] at hr
      have hn := hr.1
      have hc (d : Bool) : direct R ⟨i,p ++ [d],t+1,c,step c d⟩ := by
        intro _
        exact ⟨by simp [hn],(mem_kids _ _).mpr ⟨c,mem_singleton_self _,d,rfl⟩⟩
      rcases List.mem_cons.mp ha with rfl | hm
      · exact h
      rcases List.mem_append.mp hm with hl | hr
      · exact ih (hc false) _ hl
      exact ih (hc true) _ hr
    simp

theorem all_direct {R : ℕ → Slice} {W : Finset Pin} (i : ℕ) (l : List Arm)
    (h : ∀ a ∈ l, 10 ≤ a.departure → a.parent ∈ R a.departure ∧ a.child ∈ kids {a.parent}) :
    ∀ a ∈ refs R W i l, direct R a := by
  induction l generalizing i with
  | nil => simp [refs]
  | cons y l ih =>
    intro a ha
    rw [refs] at ha
    rcases List.mem_append.mp ha with hm | hm
    · refine tree_direct ?_ _ hm
      intro ht
      have hd := h y (List.mem_cons_self ..) ht
      exact ⟨iff_of_true rfl hd.1,hd.2⟩
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ hm

variable (path : ℕ → Site) (bit : ℕ → Bool)
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

theorem ordered_direct : ∀ a ∈ refs Q W 0 L, direct Q a := by
  apply all_direct
  intro a ha ht
  simp only [Arm.ordered,Arm.pairAt,List.mem_append,List.mem_map,List.mem_flatMap] at ha
  rcases ha with ⟨y,_,rfl⟩ | ⟨j,hj,d,_,rfl⟩
  · exact False.elim (by change 10 ≤ 7 at ht; omega)
  have hu := List.mem_range.mp hj
  refine ⟨?_,(mem_kids _ _).mpr ⟨_,mem_singleton_self _,d,rfl⟩⟩
  dsimp
  rw [fullRoots,if_pos (by omega)]
  exact mem_singleton_self _

#print axioms ordered_direct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
