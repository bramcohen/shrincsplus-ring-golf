import Uniform2754SmallDueTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}
abbrev EndQuote := ℕ → ℕ → ℚ

def orientedEnd (g : H → Status) (u : ℕ) (l m : Mask) (p : Pick H) (V : EndQuote) (x : Bits 4) :=
  base g u 7 (stencil 7 x) l
    (fun r z => avg (fun t => Masks.ind (matchesMask 7 m r z t)) * V (tagOf l r) (stays r)) p /
    (radix 7:ℚ)^Fintype.card H

def endTicket (u k : ℕ) (n : Bool → ℕ) (l m : Mask) (V : EndQuote) :=
  resolve l (fun v a => ticketPrice u 7 k n l v m (V a))

theorem endTicketEq (h : FullFits 7 g w) (hp : weight g u 7 p ≠ 0) (l m : Mask) (V : EndQuote) :
    avg (orientedEnd g u l m p V) = endTicket u w.k (load p) l m V := by
  have n := liveLoad h hp
  have lim : populationSize (clip w).k (load p) ≤ Fintype.card (Fin q) := by
    simp only [populationSize,clip,Fintype.card_fin]
    omega
  let Y (x : Bits 4) (v : Bool) (a : ℕ) := normalizedPrice l (stencil 7 x) v m (V a) g u 7 p
  refine Eq.trans (b:=avg fun x => resolve l (Y x)) ?_ ?_
  · apply congrArg avg
    funext x
    exact (congrArg (· / (radix 7:ℚ)^Fintype.card (Fin q)) (peel g u 7 (stencil 7 x) l p
      (fun a y z => avg (fun t => Masks.ind (matchesMask 7 m y z t)) * V a (stays y)))).trans
      (resolveDiv _ _ _)
  rw [resolveAvg]
  apply congrArg (resolve l)
  funext v a
  simp_rw [Y,shortPrice _ _ _ _ _ hp (clipped h) lim]
  exact ticketEq u 7 w.k (load p) l v m (V a)
#print axioms endTicketEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
