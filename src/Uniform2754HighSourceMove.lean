import Uniform2754HighSourceFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
theorem moveSuffix (σ : Equiv.Perm (Fin n)) (b : Bucket n) (e : suffix k n x i b) :
    suffix k n x i (b ∘ σ) := by
  exact ⟨fun t h l => by
    rcases e.1 t h l with z|⟨a,r,f⟩
    · exact Or.inl (Event.joined_mono k b (b ∘ σ) (fun j => ⟨σ.symm j,by simp⟩) _ _ _ z)
    exact Or.inr ⟨σ.symm a,by simpa [Event.tapes] using r,by simpa using f⟩,by
      obtain ⟨⟨a,w⟩,⟨d,z⟩,v⟩ := e.2
      refine ⟨⟨σ.symm a,by simpa using w⟩,⟨σ.symm d,by simpa using z⟩,?_⟩
      rcases v with ⟨c,q⟩|v
      · exact Or.inl ⟨σ.symm c,by simpa using q⟩
      right
      intro c
      obtain ⟨l,r⟩ := v c
      exact ⟨σ.symm l,by simpa using r⟩⟩

theorem moveCost (σ : Equiv.Perm (Fin n)) (H : Box n) :
    tailCost (suffix k n x i) (H ∘ σ) = tailCost (suffix k n x i) H := by
  have u (b : Bucket n) : suffix k n x i (b ∘ σ) ↔ suffix k n x i b :=
    ⟨fun p => by simpa [Function.comp_def] using moveSuffix k x i σ.symm _ p,
      moveSuffix k x i σ b⟩
  have w (b : Bucket n) : history (H ∘ σ) (b ∘ σ) ↔ history H b :=
    ⟨fun p a => by simpa using p (σ.symm a),fun p a => p (σ a)⟩
  unfold tailCost probability avg
  congr 1
  rw [←Equiv.sum_comp (shiftBucket σ)]
  apply sum_congr rfl
  intro b _
  change Masks.ind (history (H ∘ σ) (b ∘ σ) ∧ suffix k n x i (b ∘ σ)) = _
  rw [u,w]
#print axioms moveCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
