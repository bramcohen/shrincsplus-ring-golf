import Uniform2754ImagesPrior
import Alias29RingPlan
namespace Alias29.U2754.Images.Bank
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
open Alias29.Images.Tree.FixedLeaf (Same pureEq bindEq)
open Alias29.Shortage.Final (table on_table)
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600
attribute [local irreducible] book table initialData

private theorem mapSame {A B : Type} {h g : Hash} {u : OracleComp HashSpec A}
    (f : A → B) (a : Same h g u) : Same h g (f <$> u) := by
  unfold Same at *
  rw [evalWithAnswerFn_map,evalWithAnswerFn_map,a]

variable (p : Batch) {h g : Hash}
def readsEqual (p : Batch) (h g : Hash) : Prop :=
  ∀ i n, n ≤ 35 → ∀ x y,
    h (ringQ p.hdr ((p.spec i).serial n) x y) = g (ringQ p.hdr ((p.spec i).serial n) x y)

theorem priorEq (hl : 2 ≤ p.layer) (tag : p.hdr.toNat % 256 = 231) (c : Context) :
    readsEqual p (table (initialData c)) (table c) := by
  intro i n hn x y
  let q := ringQ p.hdr ((p.spec i).serial n) x y
  have hi : q ∈ book := included rfl
  exact (on_table (initialData c) q hi).trans
    ((batch_input c p i n hn hl tag x y).trans (on_table c q hi).symm)

variable (e : readsEqual p h g)
include e
theorem absorbSame (i n : ℕ) (hn : n ≤ 35) (x y : Node) (f : BitVec 256 → Node) :
    Same h g (absorb f p.hdr ((p.spec i).serial n) x y) :=
  mapSame f (e i n hn x y : Same h g (hQuery (ringQ p.hdr ((p.spec i).serial n) x y)))

theorem chainSame (i n : ℕ) (hn : n ≤ 35) (w : Bool) (x : Node) :
    Same h g (chain (p.spec i) n w x) := by
  induction n generalizing w x with
  | zero => rw [chain];exact pureEq _
  | succ n ih =>
    rw [chain]
    exact bindEq (absorbSame p e i n (by omega) x 0 (nextVal w))
      (fun a => mapSame _ (ih (by omega) false a))

theorem bodySame (i : ℕ) : Same h g (Body (p.spec i) (p.input i)) := by
  have b := (p.degree i).le.trans p.hc
  apply bindEq _ (fun a => chainSame p e i _ b _ a)
  cases t : p.input i with
  | pair x y n => rw [t] at b;exact absorbSame p e i n b _ _ _
  | seed x => exact absorbSame p e i 35 le_rfl _ _ _

theorem sweepSame (n i : ℕ) : Same h g (p.sweep n i) := by
  induction n generalizing i with
  | zero => rw [Batch.sweep];exact pureEq _
  | succ n ih =>
    rw [Batch.sweep]
    exact bindEq (bodySame p e i) (fun a => mapSame _ (ih (i+1)))
#print axioms priorEq
#print axioms sweepSame
end
end Alias29.U2754.Images.Bank
