import Uniform2754ChainRepairExtra
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
variable {j : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def surcharge (c x : ℚ) (V : ℕ → ℚ) (z : Spot) :=
  delta c d.w.width d.w.depth z * (1+x*V z.1)

def chargeAll (c o x : ℚ) (V : ℕ → ℚ) :=
  let D := slotsHere d.w.width d.w.depth
  let u := d.surcharge c x V
  Extra.base o u D * Extra.bumps o u d.aliasR D (names xs)

theorem markBound (S : Finset Spot) {x : ℚ} (hx : 0≤x) (V : ℕ → ℚ) (hv : ∀ i,0≤V i)
    (m : ℕ) :
    subsetCost S (fun z => V z.1) m * x^m ≤ ∏ z∈S,(1+x*V z.1) := by
  rw [prod_one_add,subsetCost,sum_mul]
  have h := show S.powersetCard m ⊆ S.powerset from fun _ e => mem_powerset.mpr (mem_powersetCard.mp e).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h
    (fun t _ _ => prod_nonneg (fun _ _ => mul_nonneg hx (hv _))))
  refine le_of_eq (sum_congr rfl fun t e => ?_)
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp e).2,mul_comm]

theorem lifted {c o A x : ℚ} (hc : 1≤c) (ho : 0≤o) (ha : 0≤A)
    (hx : 0≤x) (V : ℕ → ℚ) (hv : ∀ i,0≤V i) (m : ℕ)
    (budget : d.uniformBudget o A) :
    d.terms c V m * x^m ≤ d.prior * A * d.chargeAll c o x V := by
  have hd (z) : 0≤d.surcharge c x V z :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hc)) (add_nonneg zero_le_one (mul_nonneg hx (hv _)))
  have hr (i z) : 0≤d.aliasR i z := followNN .. 
  have pp : 0≤d.prior := mul_nonneg (probNN _) (probNN _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ho hd hr (names xs)
    (slotsHere d.w.width d.w.depth)) (mul_nonneg pp ha))
  rw [terms,sum_mul,Extra.total,mul_sum]
  refine sum_le_sum fun S h => ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (markBound S hx V hv m) (d.importanceNN hc _)).trans ?_
  unfold importance
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d.massBound (mem_powerset.mp h) budget) (factorNN hc _ _ _))
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg hx (hv _)))).trans (le_of_eq ?_)
  simp only [surcharge,prod_mul_distrib,factor]
  ring

theorem quoted {c o A x : ℚ} (hc : 1≤c) (ho : 0≤o) (ha : 0≤A)
    (V : ℕ → ℚ) (hv : ∀ i,0≤V i) (m : ℕ) (hx : 0≤x) (nz : 0<x^m)
    (budget : d.uniformBudget o A) :
    d.terms c V m ≤ d.prior * A * (d.chargeAll c o x V / x^m) := by
  rw [←mul_div_assoc,le_div_iff₀ nz]
  exact d.lifted hc ho ha hx _ hv m budget
#print axioms quoted
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

