import Uniform2754ChainRepairGapExtract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {n b c : ℕ} {z x : Core k} {r : Choice}

def admits (c : ℕ) (r : Choice) := r.shape=.dark ∨
  (r.shape.first ≤ c ∧ ((r.shape.atSlot 3).live=true ∨ r.shape.finalBit ≤ c+1))

theorem admitShort (s : Short b c z x r) : admits c r := by
  unfold Short at s
  split at s
  · exact Or.inl (by assumption)
  refine Or.inr ⟨s.1,?_⟩
  have h := s.2
  split at h
  · exact Or.inl (by assumption)
  exact Or.inr h.1

theorem shortPos (u b c : ℕ) (g : Status) (m : Bool) (q : Choice) :
    0 ≤ shortCost u b c g m q := by
  have := costPos g u b m q
  unfold shortCost
  split_ifs <;> positivity

def branchFee (u b c : ℕ) (g : Fin n → Status) (q : Fin n → Choice) :=
    ∏ a,shortCost u b c (g a) (mark4 q a) (q a)

theorem branchPos (u b c : ℕ) (g : Fin n → Status) (q : Fin n → Choice) :
    0 ≤ branchFee u b c g q := prod_nonneg (fun _ _ => shortPos ..)
#print axioms branchPos
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
