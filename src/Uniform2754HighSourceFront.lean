import Uniform2754HighSourceOrderedRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable {n : ℕ} {P : Bucket n → Prop} {s : Boxes n}

def tailCost (Q : Bucket n → Prop) (H : Box n) :=
  probability (fun b => history H b ∧ Q b)

theorem exactFamily.join (p : exactFamily s P) (Q : Bucket n → Prop) :
    probability (fun b => P b ∧ Q b) = ∑ H ∈ s, tailCost Q H := by
  have e (b : Bucket n) : Masks.ind (P b ∧ Q b) =
      ∑ H ∈ s, Masks.ind (history H b ∧ Q b) := by
    by_cases f : P b ∧ Q b
    · obtain ⟨H,m,u⟩ := (p.1 b).mp f.1
      rw [sum_eq_single H]
      · simp only [Masks.ind,if_pos f,if_pos (And.intro u f.2)]
      · intro J d j
        exact if_neg (fun v => j (p.2 b J H d m v.1 u))
      exact fun d => (d m).elim
    rw [show Masks.ind (P b ∧ Q b)=0 from if_neg f]
    exact (sum_eq_zero (fun H m => if_neg
      (fun h => f ⟨(p.1 b).mpr ⟨H,m,h.1⟩,h.2⟩))).symm
  unfold tailCost probability avg
  simp_rw [e]
  rw [sum_comm,Finset.sum_div]

variable (k : Fin 3) (x : Ticket) (i : ℕ) (g : List Cover.Tile)
def frontRule (hi : i<44) (f : Fin g.length ↪ Fin n) :=
  (firstRule k n x i hi).both
    (Rule.every univ.toList (fun j b => occupied k x i (g.get j) (b (f j)))
      (fun j => atLabel (f j) (occupied k x i (g.get j))))

theorem splitRoles (hi : i<44) (f : Fin g.length ↪ Fin n) :
    priceBoxes (roleRule k x i g hi f).yes =
      ∑ H ∈ (frontRule k x i g hi f).yes, tailCost (suffix k n x i) H := by
  rw [←(roleRule k x i g hi f).pass.total,
      ←(frontRule k x i g hi f).pass.join (suffix k n x i)]
  apply congrArg probability
  funext b
  apply propext
  simp only [fixedRole,sides,mem_toList,mem_univ,forall_true_left]
  tauto
#print axioms splitRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
