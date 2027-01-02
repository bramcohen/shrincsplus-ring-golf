import Uniform2752LargeFirstJointDraw

/-! RetainedContact2752 §1. Keep the exact rank mask as an index of
the coefficient and gather the guards and routes before charging a tag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem gather_masks {I V U M : Type} [Fintype I] [Fintype V] [Fintype U] [Fintype M]
    [DecidableEq M] (read : V → U → M) (f : I → V → M → ℚ) :
    (∑ i, avg (fun z : V × U => f i z.1 (read z.1 z.2))) =
      (∑ v, ∑ m, ((∑ i, f i v m) / Fintype.card V) *
        ∑ u with read v u = m, (1 : ℚ)) / Fintype.card U := by
  unfold avg
  rw [← sum_div,Fintype.card_prod,Nat.cast_mul,← div_div]
  apply congrArg (· / (Fintype.card U : ℚ))
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm,sum_div]
  simp only [sum_filter,mul_sum,mul_ite,mul_one,mul_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp

variable {q h : ℕ}

def tagWeight (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (a : ℕ) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (M : Fin 11 → Miss) : ℚ :=
  (∑ g : Fin h → Fin q, if positioned (relSites k (r,v)) 0 g δ then
    ∑ xs ∈ D with nearTag xs = a, rawMass P k j xs t r M S K T v else 0) /
      Fintype.card (Fin q → Tape45 (Event.width k))

def ticketMass (k : Fin 3) (q : ℕ) (r : Ticket)
    (weight : (Fin q → Tape45 (Event.width k)) → (Fin 11 → Miss) → ℚ) :=
  ∑ v, ∑ M, weight v M * ∑ u : Pool (Option (Fin q)) Ranks
    with tapeMask (bundle45 k v) (Event.path k r) u = M, (1 : ℚ)

theorem age_mass (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (a : ℕ) (r : Ticket) :
    Front.ageBill D nearTag (routeAt P k j t S K T δ) a r =
      ticketMass k q r (tagWeight P k j t S K T δ D a r) /
        Fintype.card (Pool (Option (Fin q)) Ranks) := by
  rw [age_joint]
  exact gather_masks (fun v => tapeMask (bundle45 k v) (Event.path k r))
    (fun (g : Fin h → Fin q) v M => if positioned (relSites k (r,v)) 0 g δ then
      ∑ xs ∈ D with nearTag xs = a, rawMass P k j xs t r M S K T v else 0)

#print axioms gather_masks
#print axioms age_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
