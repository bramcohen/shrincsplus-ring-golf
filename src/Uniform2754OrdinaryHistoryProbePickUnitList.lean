import Uniform2754OrdinaryHistoryProbePickUnitFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Pool Pool.BidRow Signed
variable {X I : Type} {p : X → Path} {w : Path} {q : Vector11}

def netList {n : ℕ} (first : Bool) (fee : Fin n → Bool → ℚ) : List (ℚ × ℚ) :=
  match n with
  | 0 => []
  | m+1 =>
    (max (fee 0 false) ((if first then 12 else 32+6*((m+1:ℕ):ℚ))*fee 0 true),fee 0 true) ::
      netList false (fun i : Fin m => fee i.succ)

theorem netCost {n : ℕ} (a : Fin n → BidRow I p w q) (v : Fin n → ℚ)
    (fee : Fin n → Bool → ℚ)
    (pos : ∀ i,0 ≤ v i)
    (ha : ∀ i,(a i).M = v i * fee i false)
    (hb : ∀ i,(a i).b = v i * fee i true)
    (f : ℕ → ℚ) (j : ℕ) (first : Bool) :
    mix (if first then wholeList a else receiptRest (List.ofFn a)) f j =
      (∏ i,v i) * mix (netList first fee) f j := by
  induction n generalizing j first with
  | zero => simp [wholeList,receiptRest,netList]
  | succ n ih =>
    let rest := fun i : Fin n => a i.succ
    have step (k : ℕ) := ih rest (fun i => v i.succ) (fun i => fee i.succ)
      (fun i => pos _) (fun i => ha _) (fun i => hb _) k false
    simp only [Bool.false_eq_true,↓reduceIte,rest] at step
    have pull (x y t : ℚ) : max (v 0 * x) (t * (v 0 * y)) = v 0 * max x (t*y) := by
      rw [mul_max_of_nonneg _ _ (pos 0),mul_left_comm t]
    cases first <;>
      simp only [Bool.false_eq_true,↓reduceIte,wholeList,whole,receipt,List.ofFn_succ,
        receiptRest,List.length_ofFn,mix,step,netList,Fin.prod_univ_succ,ha,hb,
        pull] <;> ring

#print axioms netCost
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
