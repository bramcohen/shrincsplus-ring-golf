import Uniform2754HighSourceOrbitDivide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
structure ColumnProof (y : Ticket) where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  D : Bucket 3 → Demands u C n
  budget : ∀ x,actualFees u p C (D x) x
  cover : ∀ x s b,due s k y i hn hi b x ≤ invoices u C (D x) x s b
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

theorem columnPay (y : Ticket) (R : ColumnProof k i hn hi y) :
    avg (folded k i hn hi y) ≤ incoming R.u (perTriple n R.p) (adjusted R.u R.C) := by
  rw [←balance]
  apply avgMono
  intro x
  let D := restricted R.u R.C x (R.D x)
  let q := perTriple n R.p
  let L := adjusted R.u R.C
  have budget : charged R.u q L D := normalizeFees R.u R.p R.C hn R.nn x _ (R.budget x)
  have cover (s b) : due s k y i hn hi b x ≤ invoices R.u L D x s b := by
    unfold L D
    rw [invoicesEq]
    exact R.cover x s b
  by_cases h : R.u.floorAge=0
  · exact receipt R.u q L D budget x h (fun s b => due s k y i hn hi b x) cover
  have eq : disburse R.u q L x = reserve R.u q L x .full := by
    unfold disburse fee collect reserve
    simp only [if_neg h,add_zero]
  change _ ≤ disburse R.u q L x
  rw [eq]
  exact (fullOnly k i hn hi y x (R.age h)).trans
    ((avgMono (cover .full)).trans (invoiceBound R.u q L D budget x .full))

theorem columnScore (y : Ticket) (R : ColumnProof k i hn hi y) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤ score R.u R.p R.grid := by
  have z := controlFees R.u R.C R.grid R.nextStep
  have w := (columnPay k i hn hi y R).trans
    (calculation _ _ _ _ (fun a => div_nonneg (R.nn a) (by positivity)) z)
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ)≤n.descFactorial 3)).trans_eq
    (scoreDiv R.u R.p hn R.grid)

theorem selectedColumns {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (R : ∀ y,ColumnProof k i hn hi y) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => score (R y).u (R y).p (R y).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left (avgMono fun y => columnScore k i hn hi y (R y)) (Load.capPos k)
#print axioms selectedColumns
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
