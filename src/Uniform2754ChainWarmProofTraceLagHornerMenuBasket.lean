import Uniform2754ChainWarmProofTraceLagHornerMenuCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct
namespace General


def ladder (q slot J : ℕ) (C : Finset Wide.Ticket) :
    ℕ → ℕ → List (ℕ × ℕ × Finset ℕ)
  | 0,_ => []
  | n+1,h => if h=0 then [] else
    (wordCode q slot h,h,Draws.live J C h)::ladder q slot J C n (belowHeight J C h)

theorem ladderValid (q slot J : ℕ) (C : Finset Wide.Ticket) (M : Finset Wide.Ticket → Op)
    (n h : ℕ) (hn : h ≤ n) :
    shape (basket J C (PhysicalSum.ChainRim.rule q slot) M) h (ladder q slot J C n h) := by
  induction n generalizing h with
  | zero => rw [ladder,shape];omega
  | succ n ih =>
    rw [ladder]
    split
    · rw [shape];assumption
    have hp : 0 < h := by omega
    have he : belowHeight J C h < h := by
      unfold belowHeight
      apply (Finset.sup_lt_iff hp).mpr
      intro i hi
      exact (mem_filter.mp hi).2
    rw [shape]
    exact ⟨rfl,hp,he,rfl,wordEq _ _ _ hp,ih (belowHeight J C h) (by omega)⟩

def basketValue (q slot J : ℕ) (C : Finset Wide.Ticket) (F : Cost) (start : ℕ → ℕ) :=
  schedule F start (ladder q slot J C (Draws.ceiling J C) (Draws.ceiling J C))

theorem basketEq (L B q slot J : ℕ) (C : Finset Wide.Ticket) (M : Finset Wide.Ticket → Op)
    (V : ℕ → ℕ → Ticket) (w : Stream) (F : Cost) (start : ℕ → ℕ)
    (hf : ∀ i b,fee L B (V i b)=F i b) (hw : ∀ n,w n B = start n)
    (k n : ℕ) (hn : Draws.ceiling J C+n<521) :
    programWord (basket J C (PhysicalSum.ChainRim.rule q slot) M)
      (fun i => transfer L (V i)) w 521 (Draws.ceiling J C) k n B =
      basketValue q slot J C F start n k := by
  rw [←tableEq]
  refine compiled F start hf hw (fun _ => rfl) ?_ _ _ (ladderValid _ _ _ _ _ _ _ le_rfl) 521 k n hn
  change Draws.live J C 0 = ∅
  ext i
  simp [Draws.live];omega

#print axioms basketEq

def earlyOffer (q : ℕ) (big : Bool) (A : Finset Wide.Ticket) (n : ℕ) : Ticket :=
  if A.Nonempty then advanceCost q big (menu A earlyUnit) n else ⟨0,0,0,0⟩

def lateOffer (q : ℕ) (big : Bool) (A : Finset Wide.Ticket) (n : ℕ) : Ticket :=
  if A.Nonempty then cif (rateTicket q big A n) else ⟨0,0,0,0⟩

theorem earlyTransfer (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    earlyPass L q big A = transfer L (earlyOffer q big A) := by
  by_cases h : A.Nonempty
  all_goals
    funext w n B
    cases n <;> simp [earlyPass,earlyOffer,h,transfer]

theorem lateTransfer (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    latePass L q big A = transfer L (lateOffer q big A) := by
  by_cases h : A.Nonempty
  all_goals
    funext w n B
    cases n <;> simp [latePass,lateOffer,h,transfer]

#print axioms earlyTransfer
#print axioms lateTransfer
