import Uniform2754HighSourceTriple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
def sides (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ∧
  suffix k n x i b

def shiftBucket (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Bucket n) where
  toFun b := b ∘ σ
  invFun b := b ∘ σ.symm
  left_inv b := by funext j;simp
  right_inv b := by funext j;simp

theorem shiftSides (σ : Equiv.Perm (Fin n)) (b : Bucket n) (e : sides k x i b) :
    sides k x i (b ∘ σ) := by
  have d (t : ℕ) : Direct (Event.tapes k (b ∘ σ)) (Event.path k x)
      (Event.digits ∘ (b ∘ σ)) (Event.digits x) t ↔
      Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t := by
    constructor
    · rintro (⟨a,r⟩|⟨a,r,f⟩)
      · exact Or.inl ⟨σ a,r⟩
      exact Or.inr ⟨σ a,r,f⟩
    rintro (⟨a,r⟩|⟨a,r,f⟩)
    · exact Or.inl ⟨σ.symm a,by simpa [Event.tapes] using r⟩
    exact Or.inr ⟨σ.symm a,by simpa [Event.tapes] using r,by simpa using f⟩
  have u (t : ℕ) : Immediate (Event.tapes k (b ∘ σ)) (Event.path k x) t ↔
      Immediate (Event.tapes k b) (Event.path k x) t := by
    constructor
    · intro w c
      obtain ⟨a,r⟩ := w c
      exact ⟨σ a,r⟩
    intro w c
    obtain ⟨a,r⟩ := w c
    exact ⟨σ.symm a,by simpa [Event.tapes] using r⟩
  constructor
  · simp only [First,d,u]
    exact e.1
  exact ⟨fun t h l => by
    rcases e.2.1 t h l with z|⟨a,r,f⟩
    · exact Or.inl (Event.joined_mono k b (b ∘ σ) (fun j => ⟨σ.symm j,by simp⟩) _ _ _ z)
    exact Or.inr ⟨σ.symm a,by simpa [Event.tapes] using r,by simpa using f⟩,by
      obtain ⟨⟨a,w⟩,⟨d,z⟩,v⟩ := e.2.2
      refine ⟨⟨σ.symm a,by simpa using w⟩,⟨σ.symm d,by simpa using z⟩,?_⟩
      rcases v with ⟨c,q⟩|v
      · exact Or.inl ⟨σ.symm c,by simpa using q⟩
      right
      intro c
      obtain ⟨l,r⟩ := v c
      exact ⟨σ.symm l,by simpa using r⟩⟩
#print axioms shiftSides
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
