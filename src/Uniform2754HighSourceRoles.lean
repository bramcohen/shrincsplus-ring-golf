import Uniform2754HighSourceExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
variable (g : List Cover.Tile)
def fixedRole (f : Fin g.length ↪ Fin n) (b : Bucket n) :=
  sides k x i b ∧ ∀ j, occupied k x i (g.get j) (b (f j))

theorem shiftCost (f r : Fin g.length ↪ Fin n) :
    probability (fixedRole k x i g f) ≤ probability (fixedRole k x i g r) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair r f r.injective f.injective
  have a : probability (fixedRole k x i g r) =
      probability (fun b => fixedRole k x i g r (b ∘ σ)) := by
    unfold probability avg
    congr 1
    exact (Equiv.sum_comp (shiftBucket σ) (fun b => Masks.ind (fixedRole k x i g r b))).symm
  rw [a]
  apply probMono
  rintro b ⟨p,d⟩
  exact ⟨shiftSides k x i σ b p, fun j => by rw [Function.comp_apply,hσ];exact d j⟩

def roleRule (hi : i<44) (f : Fin g.length ↪ Fin n) : Rule (fixedRole k x i g f) :=
  ((firstRule k n x i hi).both (suffixRule k n x i)).both
    ((Rule.every univ.toList (fun j b => occupied k x i (g.get j) (b (f j)))
      (fun j => atLabel (f j) (occupied k x i (g.get j)))).applyIff (by simp))

theorem assignmentCost (hi : i<44) (r : Fin g.length ↪ Fin n) :
    probability (fun b => ∃ f : Fin g.length ↪ Fin n, fixedRole k x i g f b) ≤
      n.descFactorial g.length * priceBoxes (roleRule k x i g hi r).yes := by
  refine le_trans (bucketUnion _ univ (fixedRole k x i g)
    (fun _ => probability (fixedRole k x i g r)) (fun _ ⟨f,a⟩ => ⟨f,mem_univ _,a⟩)
    (fun f _ => shiftCost k x i g f r)) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin,(roleRule k x i g hi r).pass.total]
#print axioms assignmentCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
