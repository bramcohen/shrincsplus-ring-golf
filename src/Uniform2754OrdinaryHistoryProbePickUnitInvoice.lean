import Uniform2754OrdinaryHistoryProbePickUnitFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))


open Signed

def netInvoice :=
  mix (netList true (fun i => unitFee d root score early late y a.u a.g (a.labels (order i))))
    (rateTable (Fintype.card a.Live)) 0

theorem cancelAll (funded : a.Funded) :
    (∏ i,(a.centers i).M) *
      mix (wholeList (a.batchRow d q0 root score early late y order))
        (rateTable (Fintype.card a.Live)) 0 =
      (∏ j,a.N j) * a.netInvoice d root score early late y order := by
  have step := netCost (a.batchRow d q0 root score early late y order)
    (fun i => a.N (a.labels (order i)))
    (fun i => unitFee d root score early late y a.u a.g (a.labels (order i)))
    (fun i => (a.endPositive _).le) (a.massRatio d q0 root score early late y order funded)
    (a.tailRatio d q0 root score early late y order funded) (rateTable (Fintype.card a.Live)) 0 true
  simp only [↓reduceIte] at step
  have prod : (∏ i,a.N (a.labels (order i))) = a.base :=
    Equiv.prod_comp order (fun i => a.N (a.labels i))
  rw [step,prod,←mul_assoc,a.invoiceFactor]
  rfl

theorem netAccepted (funded : a.Funded)
    (sort : Named D early.D late.D r b → Equiv.Perm (Fin (Fintype.card a.Away)))
    {v : ℚ} (bound : ∑ x,a.netInvoice d root score early late x (sort x) ≤ v) :
    a.Accepted d q0 root score early late ((∏ j,a.N j) * v) := by
  apply Accepted.itemized sort
  simp_rw [a.cancelAll d q0 root score early late _ _ funded]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left bound (prod_nonneg fun j _ => (a.endPositive j).le)

#print axioms netAccepted
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
