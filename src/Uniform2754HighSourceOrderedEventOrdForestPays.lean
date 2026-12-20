import Uniform2754HighSourceOrderedEventOrdForestJoint
import Uniform2754HighSourceOrderedEventOrdGasLate

/-! Pay the canonical tree recursion from a single joint forest budget.
The empty root product is independent of the pin set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site} {P : Finset Pin}
  {H N : ℕ}
local notation "S" => table q r F roots a b H
local notation "K" => childProd q r F S
local notation "e" => bearing q r F roots b S

open RunChain
variable {L : Label}

def normal (roots : ℕ → Finset Site) (k : Field) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, t => (∏ x ∈ roots t, k t x) * normal roots k n (t+1)

theorem normal_nonneg (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (n t : ℕ) : 0 ≤ normal roots K n t := by
  induction n generalizing t with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [normal]
    exact mul_nonneg (prod_nonneg fun x _ => zero_le_one.trans (child_one hr ha hb t x)) (ih _)

theorem Local.emission_le (hL : Local roots b P e L N)
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (hN : N ≤ H) {t : ℕ} (ht : t < N) (A : Finset Pin) :
    emission q r F roots a b P N t A ≤
      (∏ x ∈ roots t, K t x) * release roots P e L t A := by
  rw [emission,release,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [Rat.cast_prod,← prod_mul_distrib]
  refine prod_le_prod (fun x _ => Rat.cast_nonneg.mpr
    (kidFac2_nonneg hr _ _ (Sfix2_nonneg hr roots ha hb P N) t x g)) ?_
  intro x _
  rw [kidFac2_Sfix2]
  exact children_le hr ha hb end0 P (m:=N-t-1) (t:=t) (by omega)
    (hL.label_le hr ha hb end0 hN _ _ (by omega)) x g

theorem Local.split (hL : Local roots b P e L N)
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (hN : N ≤ H) :
    SplitBound q r F roots a b P N (fun t B =>
      normal roots K (N-t) t * budget roots P e L (N-t) t B) := by
  constructor
  · intro B _
    simp [normal,budget]
  intro t ht B _
  rw [show N-t = N-(t+1)+1 by omega,normal,budget,mul_sum]
  refine sum_le_sum fun A _ => ?_
  have hv := budget_nonneg (roots:=roots) (P:=P)
    (bearing_nonneg (roots:=roots) hr hb (table_nonneg hr ha hb H (roots:=roots))) hL.nonneg
    (N-(t+1)) (t+1) (B \ A)
  refine le_trans (mul_le_mul_of_nonneg_right (hL.emission_le hr ha hb end0 hN ht A)
    (mul_nonneg (normal_nonneg hr ha hb _ _) hv)) ?_
  exact le_of_eq (by ring)

def joint (roots : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
    (N : ℕ) := budget roots P E (labels roots b P E N) N 0 P

theorem pays (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (hN : N ≤ H) (Q : Family N) :
    Pays q r F roots a b Q
      (normal roots K N 0 * joint roots b (pinsOf 0 Q) e N) := by
  have he := bearing_nonneg hr hb (table_nonneg hr ha hb H (roots:=roots)) (roots:=roots)
  exact ⟨_,(labels_local hb he).split hr ha hb end0 hN,le_rfl⟩

#print axioms Local.emission_le
#print axioms Local.split
#print axioms pays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
