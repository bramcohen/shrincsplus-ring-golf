import SourceTerminal2752

/-! SourceLean2752.md, Prefix with no rounding of intermediate states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
namespace FoldFees

def ratio (k : Fin 3) (b : Fin 11) : ℕ × ℕ :=
  if b.val = 0 then (1,1)
  else if b.val ≤ 2 then (Event.width k,Event.width k - 1)
  else if b.val = 3 then (31,30)
  else if b.val = 4 then (481,480)
  else (1,1)

theorem ratio_spec (k : Fin 3) (b : Fin 11) :
    0 < (ratio k b).2 ∧ commonRate k b = ((ratio k b).1 : ℚ) / (ratio k b).2 := by
  fin_cases k <;> fin_cases b <;> decide +kernel

def scanNat (n r : ℕ) (g : ℕ → ℕ) :=
  ∑ i ∈ range (n+1), n.choose i * r^i * g i

def dualNat (n p : ℕ) (g : ℕ → ℕ → ℕ) :=
  scanNat p 4 (fun t => scanNat (n-p) 2 (fun e => g (t+e) t))

def freeNat (n q r d : ℕ) (g : ℕ → ℕ) :=
  ∑ i ∈ range (n+1), n.choose i * r^i * d^(q-i) * g i

theorem scan_eq (n r U : ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ)
    (h : ∀ i, f i = (g i : ℚ) / U) :
    scan n (Cohorts.unit n r) f = (scanNat n r g : ℚ) / U := by
  simp only [scan,Cohorts.unit,scanNat,h,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Finset.sum_div,mul_div_assoc,mul_assoc]

theorem dual_eq (n p U : ℕ) (f : ℕ → ℕ → ℚ) (g : ℕ → ℕ → ℕ)
    (h : ∀ i j, f i j = (g i j : ℚ) / U) :
    dualScan n p f = (dualNat n p g : ℚ) / U := by
  unfold dualScan dualNat
  refine scan_eq p 4 U _ _ fun t => ?_
  exact scan_eq (n-p) 2 U _ _ (fun e => h (t+e) t)

theorem free_eq (n q r d U : ℕ) (hn : n ≤ q) (hd : 0 < d)
    (f : ℕ → ℚ) (g : ℕ → ℕ) (h : ∀ i, f i = (g i : ℚ) / U) :
    scan n (Cohorts.unit n ((r : ℚ) / d)) f =
      (freeNat n q r d g : ℚ) / ((d^q * U : ℕ) : ℚ) := by
  simp only [scan,Cohorts.unit,freeNat,h,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Finset.sum_div,div_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp : (d : ℚ)^q = (d : ℚ)^(q-i) * (d : ℚ)^i := by
    rw [← pow_add,Nat.sub_add_cancel (le_trans (Nat.lt_succ_iff.mp (mem_range.mp hi)) hn)]
  rw [hp]
  by_cases hu : U = 0
  · simp [hu]
  field_simp
  <;> ring

def planNat (s : Marked) (n q r d : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :=
  dualNat s.base.two s.two fun i p =>
    dualNat s.base.three s.three fun j w =>
      freeNat n q r d fun l => g (i+j+l) i p j w

theorem plan_eq (s : Marked) (n q r d U : ℕ) (hn : n ≤ q) (hd : 0 < d)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ a i p j w, f a i p j w = (g a i p j w : ℚ) / U) :
    Offset.planned s n ((r : ℚ)/d) f =
      (planNat s n q r d g : ℚ) / ((d^q * U : ℕ) : ℚ) := by
  unfold Offset.planned planNat
  refine dual_eq _ _ _ _ _ fun i p => dual_eq _ _ _ _ _ fun j w => ?_
  exact free_eq n q r d U hn hd _ _ (fun l => h (i+j+l) i p j w)

#print axioms ratio_spec
#print axioms scan_eq
#print axioms dual_eq
#print axioms free_eq
#print axioms plan_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
