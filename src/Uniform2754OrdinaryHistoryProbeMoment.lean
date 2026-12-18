import Uniform2754OrdinaryHistoryProbeTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)

def rewarded (W : Probe → ℚ) (U : Finset Probe) (a : Ticket) :=
  if probe k j r a (.early j b) then 0 else
    ∏ q ∈ U,if probe k j r a q then W q else 1

def weightedSweep (G : Ticket → ℚ) : ℕ → Finset Probe → ℚ
  | 0,T => Masks.ind (T=∅)
  | n+1,T => avg fun a => G a * weightedSweep G n (T.filter fun q => ¬probe k j r a q)

theorem weightedEmpty (G : Ticket → ℚ) (n : ℕ) :
    weightedSweep k j r G n ∅ = (avg G)^n := by
  induction n with
  | zero => simp [weightedSweep,Masks.ind]
  | succ n ih =>
    rw [weightedSweep]
    simp only [filter_empty,ih]
    rw [pow_succ' (avg G) n,avg,←sum_mul,avg,div_mul_eq_mul_div]

variable (W : Probe → ℚ) (U : Finset Probe)
theorem compareMoment (hW : ∀ q ∈ U,1 ≤ W q) (n : ℕ) (T V : Finset Probe) (hV : V ⊆ U) :
    (∏ q ∈ V,W q)*probeSweep k j r b n (T∪V) ≤
    weightedSweep k j r (rewarded k j r b W U) n T := by
  induction n generalizing T V with
  | zero =>
    by_cases e : T∪V=∅
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp e
      simp [probeSweep,weightedSweep]
    rw [probeSweep,Masks.ind,if_neg e,mul_zero,weightedSweep,Masks.ind]
    split <;> norm_num
  | succ n ih =>
    rw [probeSweep,weightedSweep,←avgTimes]
    apply avgMono
    intro a
    unfold rewarded
    by_cases d : probe k j r a (.early j b)
    · simp [d]
    rw [if_neg d,if_neg d,filter_union]
    let P := fun q => probe k j r a q
    have e : (∏ q ∈ V,W q) =
        (∏ q ∈ V,if P q then W q else 1) * ∏ q ∈ V.filter (fun q => ¬P q),W q := by
      rw [←prod_filter,prod_filter_mul_prod_filter_not]
    have u : (∏ q ∈ V,if P q then W q else 1) ≤ (∏ q ∈ U,if P q then W q else 1) := by
      have e' (q) (h : q ∈ U) : 1 ≤ (if P q then W q else 1) := by
        split
        · exact hW _ h
        exact le_rfl
      rw [←prod_sdiff hV]
      exact le_mul_of_one_le_left
        (prod_nonneg (fun q h => zero_le_one.trans (e' q (hV h))))
        (one_le_prod (fun q h => e' q (mem_sdiff.mp h).1))
    rw [e,mul_assoc]
    have lo (q) (h : q ∈ U) : 0 ≤ W q := zero_le_one.trans (hW q h)
    exact mul_le_mul u (ih _ _ (Subset.trans (filter_subset _ _) hV))
      (mul_nonneg (prod_nonneg fun q h => lo q (hV (mem_filter.mp h).1)) (probeSweepNN ..))
      (prod_nonneg fun q h => by split;exact lo q h;exact zero_le_one)

#print axioms weightedEmpty
#print axioms compareMoment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
