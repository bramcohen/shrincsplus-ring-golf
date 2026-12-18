import Uniform2754HighSourceOrbits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {n : ℕ} {Q : Bucket n → Prop}

def overlap (G H : Ticket → Prop) := probability (fun y => G y ∧ H y)

theorem pairedCost (r : Rule Q) (H : Box n) :
    tailCost Q H = ∑ G ∈ r.yes, ∏ a, overlap (G a) (H a) := by
  have eq : (fun b => history H b ∧ Q b)=(fun b => Q b ∧ history H b) := by
    funext b
    exact propext and_comm
  rw [tailCost,eq,r.pass.join (history H)]
  apply sum_congr rfl
  intro G _
  have f : (fun b => history G b ∧ history H b) = history (meetBox G H) :=
    funext fun b => propext (meetHistory G H b).symm
  rw [tailCost,f,historyProb]
  rfl

theorem transferCost (r : Rule Q) (H F : Box n) (c : Fin n → ℚ)
    (nn : ∀ a, 0≤c a)
    (fee : ∀ G ∈ r.yes, ∀ a, overlap (G a) (H a) ≤ c a * overlap (G a) (F a)) :
    tailCost Q H ≤ (∏ a, c a) * tailCost Q F := by
  rw [pairedCost r H,pairedCost r F,mul_sum]
  apply sum_le_sum
  intro G hg
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => probNN _) (fun a _ => fee G hg a)

variable (k : Fin 3) (x : Ticket) (i : ℕ)
structure Projection (H F : Box n) where
  σ : Equiv.Perm (Fin n)
  c : Fin n → ℚ
  nn : ∀ a, 0 ≤ c a
  fee : ∀ G ∈ (suffixRule k n x i).yes, ∀ a,
    overlap (G a) (H (σ a)) ≤ c a * overlap (G a) (F a)

theorem projected {H F : Box n} (p : Projection k x i H F) :
    tailCost (suffix k n x i) H ≤ (∏ a, p.c a) * tailCost (suffix k n x i) F := by
  rw [←moveCost k x i p.σ H]
  exact transferCost (suffixRule k n x i) (H ∘ p.σ) F p.c p.nn p.fee
#print axioms projected
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
