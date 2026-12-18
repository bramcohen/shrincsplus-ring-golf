import Uniform2754OrdinaryHistoryProbePickBandsMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def exit (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i s : Bool)
    (g : H → Status) (a : ℕ) (j : Band) :=
  max 0 (∑ m ∈ Partial.missing d,mask g u k (stencil 7 x) (Partial.due i d m) m C s a j)

theorem collectExit (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i s : Bool)
    (g : H → Status) (a : ℕ) :
    exitKept u k d C x i g ≤ ∑ j,exit u k d C x i s g a j := by
  unfold exitKept exit
  apply max_le (sum_nonneg fun _ _ => le_max_left ..)
  refine le_trans ?_ (sum_le_sum fun _ _ => le_max_right ..)
  exact collect _ _ _ fun _ => collectMask .. 

def step (u b k : ℕ) (f : Fin 4 → Bool) (Q : ℕ → Paired.Local H)
    (i s : Bool) (g : H → Status) (a : ℕ) :=
  ∑ d : Mask,jointSum g u b f (needMask i d) defer
    (Paired.History2754Arrival.kept (b:=b) k (needMask i d) g fun r =>
      quoteWord b d (Q (max a (Paired.History2754Arrival.count g r)) (pending d) (Paired.paid s d)) g defer r) /
    (radix b:ℚ)^Fintype.card H

theorem collectStep (u b k : ℕ) (f : Fin 4 → Bool) (F : Paired.Local H)
    (Q : Band → ℕ → Paired.Local H)
    (h : ∀ a i s g,F i s g ≤ ∑ j,Q j a i s g)
    (i s : Bool) (g : H → Status) (a : ℕ) :
    keepFee u b k f defer (fun _ => F) i s g ≤ ∑ j,step u b k f (Q j) i s g a := by
  unfold keepFee step
  refine collect _ _ _ fun d => collectJoint _ _ _ _ _ _ _ _ fun r t => ?_
  unfold quoteWord
  exact shares _ _ _ (nonnegAvg _) (h _ _ _ _)

def run (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) : ℕ → ℕ → Paired.Local H
  | 0 => fun a i s g => avg fun x => exit u k d C x i s g a j
  | p+1 => fun a i s g =>
    let c := 7-(p+1)
    avg fun f => step u c k (stencil c f) (run u k d C j p) i s g a

theorem collectRun (u k : ℕ) (d : Fin 4) (C : RowCost H)
    (p a : ℕ) (i s : Bool) (g : H → Status) :
    keptRoll u k d C p i s g ≤ ∑ j,run u k d C j p a i s g := by
  induction p generalizing a i s g with
  | zero =>
    simp only [keptRoll,run]
    exact collectAvg _ _ fun x => collectExit ..
  | succ p ih =>
    simp only [keptRoll,run]
    exact collectAvg _ _ fun f => collectStep _ _ _ _ _ _ ih _ _ _ _

#print axioms collectRun
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
