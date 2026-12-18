import RootMainAccept
import RootMainSite
import BuildTrial
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open _root_.Short2755.Primary.Grid.Join.Measure
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable (F : Frozen) (a : Bad)

def rateAt (t : List Digest) := max Alt131.c (Alt131.acc * density F a t)
theorem rateBounds (t : List Digest) : 0 ≤ rateAt F a t ∧ rateAt F a t ≤ 1 := by
  refine ⟨(by decide +kernel : (0:ℚ) ≤ Alt131.c).trans (le_max_left _ _),
    max_le (by decide +kernel) ?_⟩
  have unit : density F a t ≤ 1 := by
    unfold density
    refine (RootGame.mono _ ?_).trans_eq (RootGame.const _ 1)
    intro j
    refine (umean_mono ?_).trans_eq (umean_const Choice 1)
    intro x
    split <;> norm_num
  exact (mul_le_of_le_one_right (by decide +kernel : 0 ≤ Alt131.acc) unit).trans (by decide +kernel)

def highAt (t : List Digest) :=
  (draw a).ev fun j => HighTail.excess (cls j) (gather (decode F) j t [])
def lowAt (t : List Digest) (j : P) :=
  if j ∈ live a then FitsCert.value (cls j)
    (collect (decode F) t (fun _ => 0) default j) else 0

theorem whole (t : List Digest) :
    Alt131.acc*density F a t ≤ (∑ j, lowAt F a t j)/2^127 + Alt131.acc*highAt F a t := by
  have h : scale*density F a t ≤ ∑ j, lowAt F a t j + scale*highAt F a t := by
    unfold density highAt Law.ev
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    dsimp only
    rw [←mul_assoc,←mul_assoc]
    by_cases mem : j ∈ live a
    · rw [lowAt,if_pos mem]
      apply siteCover _ _ _ (observed (decode F) j t) _ ((draw a).pos j)
      have eq : (draw a).wt j = Distinct.rate (weight a) (cls j) := if_pos mem
      have l : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
      rw [eq]
      exact div_le_div_of_nonneg_left (by positivity) (by decide +kernel) l
    · have eq : (draw a).wt j = 0 := if_neg mem
      rw [lowAt,if_neg mem,eq,mul_zero,zero_mul,zero_mul,add_zero]
  unfold scale at h
  rw [show acc = Alt131.acc by decide +kernel] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^127 by positivity)
  linarith only [h]

open CellChoice.Build
theorem absorb {I : Type} (t : List Digest) (xs : P → I → ℚ) (z : ℚ)
    (other : I → ℚ) (i : I) (hz : 0 ≤ z) (ho : 0 ≤ other i)
    (e : ∀ j, xs j i = lowAt F a t j)
    (hh : Alt131.acc*highAt F a t ≤ other i) :
    rateAt F a t ≤ min 1 (ceilingAt xs z other i) := by
  refine le_min (rateBounds F a t).2 (max_le ?_ ?_)
  · have heavyNN : 0 ≤ ∑ j, RootInactive.heavy (xs j i) :=
      sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)
    exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (show 0 ≤ paidAt xs z other i by unfold paidAt; positivity))
  · apply (whole F a t).trans
    have h : (∑ j, lowAt F a t j)/2^127 =
        sumAt (litAt xs) i + (∑ j, RootInactive.heavy (xs j i))/2^127 := by
      simp only [sumAt,litAt,RootInactive.heavy,e,←Finset.sum_div,←add_div,
        ←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [h]
    unfold ceilingAt paidAt
    linarith only [hh,le_max_right Alt131.c (sumAt (litAt xs) i),
      div_nonneg hz (by positivity : (0:ℚ) ≤ 2^127)]
#print axioms absorb
end
end Short2755.Primary.RootGame.Counter92
