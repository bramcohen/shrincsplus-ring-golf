import Uniform2754HighSourceOrbitGhost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

structure Independent where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
  cut : Shape → ℕ
  D : Bucket 3 → Bool → Demands u C n
  budget : ∀ x v,prefixBill k i y u p C (D x v) x
  cover : ∀ x s b v,transfer k i hn hi y s (cut s) x b v ≤ invoices u C (D x v) x s b
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

def shiftedBranch (R : Independent k i hn hi y) (x : Bucket 3) :=
  collect R.u.floorAge (fun s => avg (pairCost k i hn hi y s (R.cut s) x))

theorem moveBranch (R : Independent k i hn hi y) :
    avg (folded k i hn hi y) ≤ avg (shiftedBranch k i hn hi y R) := by
  unfold shiftedBranch collect
  by_cases h : R.u.floorAge=0
  · simp only [h,if_true]
    rw [avgPlus,avgPlus,pairAvg,pairAvg,pairAvg]
    unfold folded collect marginal
    simp only [if_true]
    exact le_of_eq (by rw [avgPlus,avgPlus])
  simp only [if_neg h,add_zero]
  rw [pairAvg]
  exact avgMono fun x => fullOnly k i hn hi y x (R.age h)

theorem branchPay (early : i<8) (R : Independent k i hn hi y) :
    avg (shiftedBranch k i hn hi y R) ≤ incoming R.u (perTriple n R.p) (adjusted R.u R.C) := by
  rw [←balance]
  apply avgMono
  intro x
  let rawD := combine k i y R.u R.C (R.D x false) (R.D x true)
  let D := restricted R.u R.C x rawD
  let q := perTriple n R.p
  let L := adjusted R.u R.C
  have budget : charged R.u q L D := normalizeFees R.u R.p R.C hn R.nn x rawD
    (pairBudget k i y R.u R.p R.C _ _ early R.init x (R.budget x false) (R.budget x true))
  have cover (s b) : pairCost k i hn hi y s (R.cut s) x b ≤ invoices R.u L D x s b := by
    unfold L D rawD pairCost
    rw [invoicesEq,invoiceAdd]
    exact add_le_add (R.cover x s b false) (R.cover x s b true)
  unfold shiftedBranch
  by_cases h : R.u.floorAge=0
  · rw [h]
    exact receipt R.u q L D budget x h (fun s => pairCost k i hn hi y s (R.cut s) x) cover
  have eq : disburse R.u q L x = reserve R.u q L x .full := by
    unfold disburse fee collect reserve
    simp only [if_neg h,add_zero]
  change _ ≤ disburse R.u q L x
  rw [eq]
  simp only [collect,if_neg h,add_zero]
  exact (avgMono (cover .full)).trans (invoiceBound R.u q L D budget x .full)
theorem independentPay (early : i<8) (R : Independent k i hn hi y) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤ score R.u R.p R.grid := by
  have z := controlFees R.u R.C R.grid R.nextStep
  have w := ((moveBranch k i hn hi y R).trans (branchPay k i hn hi y early R)).trans
    (calculation _ _ _ _ (fun a => div_nonneg (R.nn a) (by positivity)) z)
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ)≤n.descFactorial 3)).trans_eq
    (scoreDiv R.u R.p hn R.grid)

theorem selectedIndependent {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (R : ∀ y,Independent k i hn hi y) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => score (R y).u (R y).p (R y).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left (avgMono fun y => independentPay k i hn hi y early (R y)) (Load.capPos k)
#print axioms selectedIndependent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
