import Uniform2754ChainLateProofLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def singleEnd (k : Fin 3) (x y : Ticket) (j r : ℕ) : Prop :=
  r ≤ j+1 ∧ (r < j+1 → ¬together k x y r) ∧
  (r = 0 ∨ together k x y (r-1) ∨
    (r ≤ j ∧ ∃ u, directObservation (Event.path k x) (Event.path k y) (r-1) u) ∨
    (2 ≤ r ∧ (Event.path k y).site (r-1) ≠ Sibling (Event.path k x) (r-2) ∧
      ∃ u, Pair ((Event.path k y).site (r-1)) (Alias29.step (Sibling (Event.path k x) (r-2)) u)))

theorem logGeometry {y : Bucket n} {a : Schedule n j}
    (g : ∀ t : Fin j, geometry k x y t.val (a t)) {i s} (e : Logged a i s) :
    (s ≤ j ∧ ∃ u, directObservation (Event.path k x) (Event.path k (y i)) (s-1) u) ∨
    (2 ≤ s ∧ (Event.path k (y i)).site (s-1) ≠ Sibling (Event.path k x) (s-2) ∧
      ∃ u, Pair ((Event.path k (y i)).site (s-1)) (Alias29.step (Sibling (Event.path k x) (s-2)) u)) := by
  cases e with
  | single t u h =>
    have m := g t
    rw [h,geometry] at m
    exact .inl ⟨t.isLt,u,m⟩
  | double t p z h eq =>
    have m := g t
    rw [h,geometry] at m
    subst i
    exact .inr ⟨by omega,(m z).1,z,(m z).2⟩

theorem singleOfPlan {y : Bucket n} {a : Schedule n j} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (i : Fin n) : singleEnd k x (y i) j (r i) := by
  obtain ⟨l,u,mid,off⟩ := g.1 i
  refine ⟨u,off,?_⟩
  rcases l.eq_or_lt with e | lt
  · rw [← e]
    rcases (anchorSpec a i).1 with z | log
    · exact .inl z
    · exact .inr (.inr (logGeometry g.2.1 log))
  · exact .inr (.inl (mid _ (by omega : anchor a i ≤ r i - 1) (by omega)))

def choicesAt (k : Fin 3) (x y : Ticket) (j : ℕ) :=
  (range (j+2)).filter (singleEnd k x y j)

theorem supportByLabel (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :
    endSet k x y j p ⊆ Fintype.piFinset (fun i => choicesAt k x (y i) j) := by
  intro r m
  obtain ⟨a,g⟩ := (mem_filter.mp m).2.1
  apply Fintype.mem_piFinset.mpr
  intro i
  have s := singleOfPlan g i
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s.1),s⟩

#print axioms supportByLabel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
