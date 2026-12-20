import Uniform2754ChainOrderedProofCondition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

def ticketCount (P : Ticket → Prop) : ℕ := (univ.filter P).card

theorem ticket_mass (P : Ticket → Prop) :
    probability P = (ticketCount P : ℚ) / Fintype.card Ticket := by
  have h (y : Ticket) : Masks.ind (P y) = if P y then (1:ℚ) else 0 := by
    unfold Masks.ind
    split <;> rfl
  simp only [probability,avg,h,ticketCount]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Every observation of a pinned helper retains its original restriction.
A pin with no tickets contributes zero. -/
def retained (pin test : Ticket → Prop) : ℚ :=
  (ticketCount (fun y => pin y ∧ test y) : ℚ) / ticketCount pin

theorem retained_eq (pin test : Ticket → Prop) :
    retained pin test = probability (fun y => pin y ∧ test y) / probability pin := by
  have h : (0 : ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  rw [ticket_mass,ticket_mass,div_div_div_cancel_right₀ h.ne']
  rfl

theorem retained_product (P H : Box n) :
    (∏ i, retained (P i) (H i)) =
      probability (Reentry.Uniform2754.HighSource.history (meetBox P H)) / probability (Reentry.Uniform2754.HighSource.history P) := by
  simp only [retained_eq,prod_div_distrib,historyProb]
  rfl

#print axioms retained_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
