import Uniform2752ReaderPopulationRisk
import Uniform2754Menu

/-! Price unordered terminals by the earlier and later positions of a
link. One double and three triple orderings are allowed for each pair.
No independence between the events is required. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

abbrev OrderedTimes (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem twice_times (n : ℕ) : 2 * Fintype.card (OrderedTimes n) ≤ n * n := by
  let f : Bool × OrderedTimes n → Fin n × Fin n :=
    fun x => if x.1 then x.2.val else x.2.val.swap
  have inj : Function.Injective f := by
    rintro ⟨b,⟨⟨i,j⟩,h⟩⟩ ⟨c,⟨⟨k,l⟩,g⟩⟩ e
    change i < j at h
    change k < l at g
    cases b <;> cases c <;> simp [f] at e <;> obtain ⟨rfl,rfl⟩ := e <;>
      first | rfl | omega
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

def doubleRate := 4 * Uniform2754.Menu.m
def tripleRate := 5 * floorQ + 6 * floorQ^2

theorem link_rate (n : ℕ) (cap : n ≤ 2^127) :
    n * floorQ^2 + Fintype.card (OrderedTimes n) * (floorQ^2 * (doubleRate + 3 * tripleRate)) ≤
      6 * n * floorQ^2 := by
  have pairs : 2 * (Fintype.card (OrderedTimes n) : ℚ) ≤ (n : ℚ) * n := by
    exact_mod_cast twice_times n
  have tiny : doubleRate + 3 * tripleRate ≤ 20 * floorQ := by decide +kernel
  have small : (n : ℚ) * floorQ ≤ 1/2 := by
    have f : 0 ≤ floorQ := by decide +kernel
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) f).trans (by decide +kernel)
  have f : 0 ≤ floorQ := by decide +kernel
  have a := mul_le_mul_of_nonneg_left tiny
    (show 0 ≤ (Fintype.card (OrderedTimes n) : ℚ) * floorQ^2 by positivity)
  have b := mul_le_mul_of_nonneg_right pairs (show 0 ≤ floorQ^3 by positivity)
  have c := mul_le_mul_of_nonneg_right small (show 0 ≤ (n : ℚ) * floorQ^2 by positivity)
  linarith only [a,b,c]

variable {Z : Type} {n : ℕ} (s : Finset Z)

theorem link_group (cap : n ≤ 2^127) (event : Z → Prop)
    (first : Fin n → Z → Prop) (two : OrderedTimes n → Z → Prop)
    (three : OrderedTimes n → Fin 3 → Z → Prop)
    (cover : ∀ z ∈ s, event z →
      (∃ i, first i z) ∨ ∃ p, two p z ∨ ∃ j, three p j z)
    (hf : ∀ i, (∑ z ∈ s, ind (first i z)) ≤ s.card * floorQ^2)
    (ht : ∀ p, (∑ z ∈ s, ind (two p z)) ≤ s.card * (floorQ^2 * doubleRate))
    (hu : ∀ p j, (∑ z ∈ s, ind (three p j z)) ≤ s.card * (floorQ^2 * tripleRate)) :
    (∑ z ∈ s, ind (event z)) ≤ s.card * (6 * n * floorQ^2) := by
  let cost := fun p z => ind (two p z) + ∑ j, ind (three p j z)
  have nn (p z) : 0 ≤ cost p z := add_nonneg (ind_nn _) (sum_nonneg fun _ _ => ind_nn _)
  have pw (z : Z) (hz : z ∈ s) :
      ind (event z) ≤ (∑ i, ind (first i z)) + ∑ p, cost p z := by
    have a := sum_nonneg (s := univ) fun i _ => ind_nn (first i z)
    have b := sum_nonneg (s := univ) fun p _ => nn p z
    by_cases e : event z
    · rw [show ind (event z) = 1 by simp [ind,e]]
      rcases cover z hz e with ⟨i,h⟩ | ⟨p,h⟩
      · refine le_trans ?_ (le_add_of_nonneg_right b)
        refine le_trans ?_ (single_le_sum (f := fun i => ind (first i z)) (fun i _ => ind_nn _) (mem_univ i))
        simp [ind,h]
      · refine le_trans ?_ (le_add_of_nonneg_left a)
        refine le_trans ?_ (single_le_sum (f := fun p => cost p z) (fun p _ => nn p z) (mem_univ p))
        unfold cost
        rcases h with h | ⟨j,h⟩
        · refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun j _ => ind_nn _))
          simp [ind,h]
        · refine le_trans ?_ (le_add_of_nonneg_left (ind_nn _))
          refine le_trans ?_ (single_le_sum (f := fun j => ind (three p j z))
            (fun j _ => ind_nn _) (mem_univ j))
          simp [ind,h]
    · rw [show ind (event z) = 0 by simp [ind,e]]
      exact add_nonneg a b
  have pc (p : OrderedTimes n) :
      (∑ z ∈ s, cost p z) ≤ s.card * (floorQ^2 * (doubleRate + 3 * tripleRate)) := by
    unfold cost
    rw [sum_add_distrib, sum_comm (s := s) (t := univ)]
    have h := sum_le_sum (s := univ) (fun j _ => hu p j)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    exact (add_le_add (ht p) h).trans (le_of_eq (by ring))
  refine (sum_le_sum pw).trans ?_
  rw [sum_add_distrib, sum_comm (s := s) (f := fun z i => ind (first i z)),
      sum_comm (s := s) (f := fun z p => cost p z)]
  refine (add_le_add (sum_le_sum fun i _ => hf i) (sum_le_sum fun p _ => pc p)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (link_rate n cap) (Nat.cast_nonneg _))

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
