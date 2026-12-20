import Uniform2754IncompleteWaveSlipTags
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

def bandTags (B i : ℕ) (inner : Bool) : List Weight → ℕ → Prop
  | [], _ => True
  | w::ws, d => (∀ m, (Test.band i inner d w m).tagged B) ∧
      bandTags B i inner ws (d+1)

theorem spreadTags {B i : ℕ} {inner : Bool} {ws : List Weight} {d : ℕ}
    (h : bandTags B i inner ws d) (v : ℕ) : (spread i inner v ws d).tagged B := by
  induction ws generalizing d with
  | nil => trivial
  | cons w ws ih =>
    rw [spread,Scheme.tagged]
    exact ⟨h.1 1,ih h.2⟩

theorem choiceTags {B : ℕ} {u : ℕ → Scheme} (h : ∀ m, (u m).tagged B) (a : ℕ) :
    (choices u a).tagged B := by
  induction a with
  | zero => trivial
  | succ a ih => exact ⟨ih,h a⟩

theorem planTags {B i : ℕ} {inner : Bool} {ws : List Weight} {d : ℕ}
    (h : bandTags B i inner ws d) (pen : ℚ≥0) (v : ℤ) (q : ℕ) :
    ((plan pen ws v q).compile i inner d).tagged B := by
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
      | exact spreadTags h v.toNat
      | trivial
      | rw [Plan.compile]
        apply choiceTags
        intro m
        exact ⟨h.1 m,fun _ => ih h.2 _ _⟩

#print axioms planTags
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
