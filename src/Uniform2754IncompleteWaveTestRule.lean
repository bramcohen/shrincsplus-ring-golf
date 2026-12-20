import Uniform2754IncompleteWaveMaskTags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight)

def Scheme.ForTests (P : Test → Prop) : Scheme → Prop
  | .grant | .fail => True
  | .test t => P t
  | .scale _ u => u.ForTests P
  | .add u v => u.ForTests P ∧ v.ForTests P
  | .join u v => u.ForTests P ∧ ∀ j, (v j).ForTests P

theorem Scheme.slipTests {P : Test → Prop} {u : Scheme} {A : Finset (Fin n)} {z : Slip n}
    (h : u.ForTests P) (m : z ∈ u.slips A) : z.fits (fun t _ => P t) := by
  induction u generalizing A z with
  | grant => simp [slips] at m; subst z; trivial
  | fail => simp [slips] at m
  | test t =>
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    exact h
  | scale c u ih =>
    obtain ⟨_,hz,rfl⟩ := mem_image.mp m
    have e := ih h hz
    exact e
  | add u v ih jh =>
    rcases mem_union.mp m with a | a
    · obtain ⟨_,hz,rfl⟩ := mem_image.mp a
      have e := ih h.1 hz
      exact e
    obtain ⟨_,hz,rfl⟩ := mem_image.mp a
    have e := jh h.2 hz
    exact e
  | join u v ih jh =>
    obtain ⟨⟨s,t⟩,hz,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_sigma.mp hz
    exact ⟨ih h.1 a,jh _ (h.2 _) b⟩

def bandTests (P : Test → Prop) (i : ℕ) (inner : Bool) : List Weight → ℕ → Prop
  | [], _ => True
  | w::ws, d => (∀ m, P (.band i inner d w m)) ∧
      bandTests P i inner ws (d+1)

theorem spreadTests {P : Test → Prop} {i : ℕ} {inner : Bool} {ws : List Weight} {d : ℕ}
    (h : bandTests P i inner ws d) (v : ℕ) : (spread i inner v ws d).ForTests P := by
  induction ws generalizing d with
  | nil => trivial
  | cons w ws ih =>
    rw [spread,Scheme.ForTests]
    exact ⟨h.1 1,ih h.2⟩

theorem choiceTests {P : Test → Prop} {u : ℕ → Scheme} (h : ∀ m, (u m).ForTests P) (a : ℕ) :
    (choices u a).ForTests P := by
  induction a with
  | zero => trivial
  | succ a ih => exact ⟨ih,h a⟩

theorem planTests {P : Test → Prop} {i : ℕ} {inner : Bool} {ws : List Weight} {d : ℕ}
    (h : bandTests P i inner ws d) (pen : ℚ≥0) (v : ℤ) (q : ℕ) :
    ((plan pen ws v q).compile i inner d).ForTests P := by
  induction ws generalizing d v q with
  | nil => rw [plan]; split <;> trivial
  | cons w ws ih =>
    rw [plan]
    split
    · trivial
    split
    · trivial
    dsimp only
    split_ifs <;> first
      | exact spreadTests h v.toNat
      | trivial
      | rw [Plan.compile]
        apply choiceTests
        intro m
        exact ⟨h.1 m,fun _ => ih h.2 _ _⟩

#print axioms Scheme.slipTests
#print axioms planTests
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
