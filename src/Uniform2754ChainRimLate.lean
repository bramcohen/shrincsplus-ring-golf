import Uniform2754ChainRimUnit
import Uniform2754ChainRimCases
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ}


variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "y0" => (Assignment.pack B x)
local notation "f0" => (unitFee d root score A Z y0 u g)
local notation "cost" => (earlyMenu d root score A Z y0)

theorem commonEnd {i : Z.D} (mem : back r b y0 i ∈ Assignment.common r b)
    (w : ℕ) : endMenu A Z y0 w i = menu (Z.menu i) lateUnit := by
  have off : i ∉ Assignment.fresh y0 := fun hh =>
    (mem_sdiff.mp ((extraIff (y:=y0) i).mpr hh)).2 mem
  funext flag
  simp only [endMenu,if_neg off]

theorem lateQuote (base : ↥(Assignment.common r b) → ℚ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n)
    (ok : (picks A Z).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (w : ℕ) (high : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (k R : ℕ) (i : Z.D) :
    quoted k (f0 (back r b y0 i))
      (ChainRim.multiplier (support x) (earlyShared x) x.1 (pool h) (fun a => padded R (cost a)) base
        (later h y0 i),padded k (endMenu A Z y0 w i)) := by
  refine lateCases h B x (fun a => padded R (cost a)) base
    (fun a => quoted k (f0 (back r b y0 i)) (a,padded k (endMenu A Z y0 w i))) i ?_ ?_ ?_
  · intro a e
    rw [commonEnd A Z B x (i:=i) (by rw [←e];exact (x.1 a).property) w,←e]
    exact pairedQuote (earlyAll root score (y:=y0) ready ok lo a) ok i e k
  · intro n e off
    rw [commonEnd A Z B x (i:=i) (by rw [←e]; exact n.property) w,←e]
    have fresh := offBoth (y:=y0) (j:=n.val) off
    exact nonsharedLate fresh.1 fresh.2 ok i e (by rw [commonStatus g n.property]; exact ready n) (pos n) k
  intro he
  exact ticketPrice root score w i he ok (fun t _ => high _ he t) k

#print axioms lateQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
