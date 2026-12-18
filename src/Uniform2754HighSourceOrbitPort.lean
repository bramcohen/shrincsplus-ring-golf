import Uniform2754HighSourceOrbitSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

def branch (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) :=
  let t := clock s i hi
  if Event.turn (x 2) t.val=(firstFrame k y i).turnBit false then
    Masks.ind (raw s k y i hn b (if v then mirror t x else x)) else 0

theorem foldedBoth (s : Shape) (x : Bucket 3) (b : Bucket n) :
    due s k y i hn hi b x =
    branch k i hn hi y s x b false + branch k i hn hi y s x b true := by
  unfold branch due foldWeight
  simp only [Bool.false_eq_true,if_false,if_true]
  split <;> simp

structure Port where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
  D : Bucket 3 → Bool → Demands u C n
  budget : ∀ x v,prefixBill k i y u p C (D x v) x
  cover : ∀ x s b v,branch k i hn hi y s x b v ≤ invoices u C (D x v) x s b
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

def ported (early : i<8) (R : Port k i hn hi y) : ColumnProof k i hn hi y where
  u := R.u
  age := R.age
  p := R.p
  nn := R.nn
  C := R.C
  D := fun x => combine k i y R.u R.C (R.D x false) (R.D x true)
  budget := fun x => pairBudget k i y R.u R.p R.C _ _ early R.init x
    (R.budget x false) (R.budget x true)
  cover := by
    intro x s b
    rw [foldedBoth,invoiceAdd]
    exact add_le_add (R.cover x s b false) (R.cover x s b true)
  grid := R.grid
  nextStep := R.nextStep

theorem paidThree {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (R : ∀ y,Port k i hn hi y) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => score (R y).u (R y).p (R y).grid) :=
  selectedColumns k i hn hi hh lo (fun z => ported k i hn hi z early (R z))
#print axioms paidThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
