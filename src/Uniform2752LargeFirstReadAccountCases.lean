import Uniform2752LargeFirstReadReady
import Uniform2752LargeFirstReadStaticPrice
import Uniform2752LargeFirstReadExitBudget
import Uniform2752LargeFirstPaidLabels

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

variable {q h : ℕ} (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (fallback : Fin q) (b : ℕ)
local notation "w" => Event.path k r

def accounts {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N] (c : Change) (date : N → ℕ)
    (front : ℚ) (d : ℕ) (β : ℚ) : Prop :=
  ∀ x, let M := p.historyMask k t w c x
    passing j t M → room q t → ready r x → (D.filter fun xs => nearTag xs = d).Nonempty →
      Nonempty (Account P p k j t δ r M c x date b K T D d β front)

variable (en : ∀ xs ∈ D, Enumerated xs) (unit : (p.rates k).price j = 1)
include en unit

theorem zero_account
    (funded : accounts P p k j t K T δ D r b .normal (fun n : Empty => n.elim)
      p.initial.zero 0 1) :
    staticPrice (h := h) P p k j t K T D r .normal p.initial.zero 0 1
      (fun M y => zeroCost P p k j t S δ r M y fallback b) := by
  intro x M _ ok fit
  refine bill_of_ready P p k j t S δ r M .normal (fun (_ : Unit) _ => none) x
    fallback (fun n : Empty => n.elim) (fun _ n => n.elim) b K T D 0 1
    (fun _ _ => False) zero_le_one en ?_ (by intro s hs; contradiction) ok unit _
    p.initial.zero0 (funded x ok fit)
  intro xs _ tag
  simpa only [selectedChange,tag,if_true] using (paid_exit w j M xs false).symm

theorem near_account (hj : j < 36) (d : Fin 6) (e : Bool)
    (funded : accounts P p k j t K T δ D r b (nearChange w j d e)
      (fun _ : Declines w j d e => j+1+d.val) (p.initial.mass d / 2)
      (d.val+1) (shareRate k j r d)) :
    staticPrice (h := h) P p k j t K T D r (nearChange w j d e) (p.initial.mass d / 2)
      (d.val+1) (shareRate k j r d)
      (fun M y => nearCost P p k j t S δ r M d e y fallback b) := by
  intro x M _ ok fit
  refine bill_of_ready P p k j t S δ r M (nearChange w j d e)
    (fun l => assign l (nearChange w j d e)) x fallback
    (fun _ : Declines w j d e => j+1+d.val) (fun l _ => l) b K T D (d.val+1) _
    (fun y => hiddenNear w j d y.1 (List.ofFn y.2)) ?_ en ?_ (near_timed w j d e hj)
    ok unit _ (div_nonneg (p.initial.mass0 d) (by norm_num)) (funded x ok fit)
  · unfold shareRate
    split <;> norm_num
  intro xs _ tag
  simpa [selectedChange,tag,nearChange] using (paid_exit w j M xs e).symm

#print axioms zero_account
#print axioms near_account
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
