import Uniform2754DrawLayout
import Uniform2754CallsSharpRetry

/-! Unconditional mass of any accepted position event for one 256-bit
frame. The required mark may depend on every decoded field except the
mark itself. No division by the probability of passing a mask. -/
namespace Uniform2754.Calls.Digest
open Alias29 (rawMass)
open Alias29.U2754.Digest (Answer Accepted Choice Place Route Ranks good limbs layout)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2500
set_option exponentiation.threshold 600

abbrev Mark := (s : Place) → Alias29.U2754.Label (s.2.1,s.2.2.2) →
  Route → Ranks → Fin 16773 → Fin 98791

variable (mark : Mark)
def decode (s : Place) (c : Choice s) : Option Place :=
  if c.2.2.2.1 = mark s c.1 c.2.1 c.2.2.1 c.2.2.2.2 then some s else none

def pick (a : Answer) : Option Place :=
  if h : good (limbs a) then
    let u := layout ⟨a,h⟩
    decode mark u.1 u.2
  else none

def selected (P : Place → Prop) (a : Answer) := ∃ s, pick mark a = some s ∧ P s
def mass (P : Place → Prop) := ∑ s : Place, if P s then rawMass s else 0
def copies : ℕ := 151 * 64 * 2^46 * 255^15 * 16773
def denom : ℕ := 29 * Alt131.Z

private theorem one_mark {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [DecidableEq D] [Fintype E] (t : A → B → C → E → D) :
    (∑ c : A × B × C × D × E, if c.2.2.2.1 = t c.1 c.2.1 c.2.2.1 c.2.2.2.2
        then (1 : ℕ) else 0) =
      Fintype.card A * (Fintype.card B * (Fintype.card C * Fintype.card E)) := by
  have one (a : A) (b : B) (c : C) :
      (∑ d : D, ∑ e : E, if d = t a b c e then (1 : ℕ) else 0) = Fintype.card E := by
    rw [sum_comm]
    simp
  simp only [Fintype.sum_prod_type,one,sum_const,card_univ,smul_eq_mul]

theorem fiber (P : Place → Prop) (s : Place) :
    (∑ c : Choice s, if ∃ r, decode mark s c = some r ∧ P r then (1 : ℕ) else 0) =
      (if P s then rawMass s else 0) * copies := by
  have eq (c : Choice s) :
      (∃ r, decode mark s c = some r ∧ P r) ↔
        c.2.2.2.1 = mark s c.1 c.2.1 c.2.2.1 c.2.2.2.2 ∧ P s := by
    unfold decode
    split <;> rename_i he <;> simp [he]
  simp only [eq]
  by_cases h : P s
  · simp only [h,and_true,if_true]
    refine (one_mark (mark s)).trans ?_
    simp only [Alias29.U2754.Label,Route,Ranks,rawMass,Fintype.card_prod,Fintype.card_fin,copies]
    ring
  · simp [h]

theorem count (P : Place → Prop) :
    (∑ a : Answer, if selected mark P a then (1 : ℕ) else 0) = mass P * copies := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => good (limbs a))]
  have yes (a : Accepted) :
      selected mark P a.val ↔ ∃ r, decode mark (layout a).1 (layout a).2 = some r ∧ P r := by
    simp only [selected,pick,dif_pos a.property]
  have no (a : {a : Answer // ¬good (limbs a)}) : ¬ selected mark P a.val := by
    simp [selected,pick,a.property]
  simp only [yes,no,if_false,sum_const_zero,add_zero]
  rw [Equiv.sum_comp layout (fun u =>
    if ∃ r, decode mark u.1 u.2 = some r ∧ P r then (1 : ℕ) else 0),Fintype.sum_sigma]
  simp only [fiber,mass,sum_mul]

theorem scale : (copies : ℚ) / 2^256 = Signing.acceptance / denom := by decide +kernel

private theorem prob_of_count {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P]
    {n : ℕ} (e : (∑ a, if P a then (1 : ℕ) else 0) = n) :
    pr P = (n : ℝ) / Fintype.card A := by
  rw [pr_card]
  rw [sum_boole,Nat.cast_id] at e
  rw [e]

theorem law (P : Place → Prop) :
    pr (selected mark P) = ((Signing.acceptance * mass P / denom : ℚ) : ℝ) := by
  rw [prob_of_count _ (count mark P),show Fintype.card Answer = 2^256 from Fintype.card_fin _]
  have e : (mass P : ℚ) * copies / 2^256 = Signing.acceptance * mass P / denom := by
    rw [mul_div_assoc,scale,←mul_div_assoc,mul_comm]
  rw [← e]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Rat.cast_div,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

#print axioms law
end
end Uniform2754.Calls.Digest
