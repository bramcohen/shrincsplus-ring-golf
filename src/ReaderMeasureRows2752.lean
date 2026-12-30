import ReaderMeasureInteger2752
import ReaderMeasureCM2752

/-! A reference column common to every secret, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Space
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
set_option exponentiation.threshold 550

variable (s : Space) (n : ℕ)

def loc (x : Population (s.draw n)) := (s.exterior n x.1,s.column n x.1)
abbrev Fibre (e : s.Exterior n) (j : Column) :=
  {x : Population (s.draw n) // s.loc n x = (e,j)}
abbrev Rows := Σ e, s.Fibre n e (0,0)

theorem fibre_card (e : s.Exterior n) (j : Column) :
    (Fintype.card (s.Fibre n e j) : ℚ) = denominator (s.draw n) * (s.marginal n e / 2^256) := by
  rw [← s.cm n e j]
  have h := count_event (s.draw n)
    (fun b => (s.exterior n b,s.column n b) = (e,j))
  refine h.trans ?_
  simp only [Prod.mk.injEq]
  <;> rfl

def reindex (e : s.Exterior n) (j : Column) :
    s.Fibre n e (0,0) ≃ s.Fibre n e j :=
  Fintype.equivOfCardEq (by
    exact_mod_cast (s.fibre_card n e (0,0)).trans (s.fibre_card n e j).symm)

def cell (ω : s.Rows n) (j : Column) : s.Leaf n :=
  (s.reindex n ω.1 j ω.2).val.1

theorem location (ω : s.Rows n) (j : Column) :
    s.exterior n (s.cell n ω j) = ω.1 ∧ s.column n (s.cell n ω j) = j :=
  Prod.mk.inj (s.reindex n ω.1 j ω.2).property

theorem row_sum (g : s.Leaf n → ℚ) :
    (∑ ω : s.Rows n, ∑ j, g (s.cell n ω j)) =
      denominator (s.draw n) * ∑ b, s.wt n b * g b := by
  refine Eq.trans ?_ (integral (s.draw n) g)
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv (s.loc n)) (fun x => g x.1)]
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp (s.reindex n e j) (fun x => g x.val.1)

theorem rows_card : Fintype.card (s.Rows n) * Fintype.card Column = denominator (s.draw n) := by
  have h := s.row_sum n (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,s.unit] at h
  exact_mod_cast h

theorem rows_nonempty : Nonempty (s.Rows n) := by
  have hp := denominator_pos (s.draw n)
  rw [← s.rows_card n] at hp
  apply Fintype.card_pos_iff.mp
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hp
  exact (Nat.lt_irrefl 0 hp)

#print axioms fibre_card
#print axioms location
#print axioms row_sum
#print axioms rows_card
#print axioms rows_nonempty
end
end Uniform2752.Reader.Prep.Measure.Space
