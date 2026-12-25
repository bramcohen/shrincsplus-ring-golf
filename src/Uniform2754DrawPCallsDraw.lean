import Uniform2754DrawPLayout
import Uniform2754CallsSharpRetry

/-! Unconditional mass of any accepted position event for one 256-bit
frame. The required mark may depend on every decoded field except the
mark itself. No division by the probability of passing a mask. -/
namespace Uniform2754.Calls.DigestP
open Alias29 (rawMass)
open Alias29.U2754.DigestP (Answer Accepted Choice Place Route Ranks good limbs layout Point)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2500
set_option exponentiation.threshold 600

abbrev Mark (P : Point) := (s : Place) → Alias29.U2754.MapP.Label P.h (s.2.1,s.2.2.2) →
  Route → Ranks → Fin 16773 → Fin P.T

variable (P : Point) (mark : Mark P)
def decode (s : Place) (c : Choice P s) : Option Place :=
  if c.2.2.2.1 = mark s c.1 c.2.1 c.2.2.1 c.2.2.2.2 then some s else none

def pick (a : Answer) : Option Place :=
  if h : good P (limbs a) then
    let u := layout P ⟨a,h⟩
    decode P mark u.1 u.2
  else none

def selected (Q : Place → Prop) (a : Answer) := ∃ s, pick P mark a = some s ∧ Q s
def mass (Q : Place → Prop) := ∑ s : Place, if Q s then rawMass s else 0
def copies (P : Point) : ℕ := P.h * 64 * 2^46 * 255^15 * 16773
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

theorem fiber (Q : Place → Prop) (s : Place) :
    (∑ c : Choice P s, if ∃ r, decode P mark s c = some r ∧ Q r then (1 : ℕ) else 0) =
      (if Q s then rawMass s else 0) * copies P := by
  have eq (c : Choice P s) :
      (∃ r, decode P mark s c = some r ∧ Q r) ↔
        c.2.2.2.1 = mark s c.1 c.2.1 c.2.2.1 c.2.2.2.2 ∧ Q s := by
    unfold decode
    split <;> rename_i he <;> simp [he]
  simp only [eq]
  by_cases h : Q s
  · simp only [h,and_true,if_true]
    refine (one_mark (mark s)).trans ?_
    simp only [Alias29.U2754.MapP.Label,Alias29.U2754.DigestP.Aux,Route,Ranks,rawMass,Fintype.card_prod,Fintype.card_fin,copies]
    ring
  · simp [h]

theorem count (Q : Place → Prop) :
    (∑ a : Answer, if selected P mark Q a then (1 : ℕ) else 0) = mass Q * copies P := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => good P (limbs a))]
  have yes (a : Accepted P) :
      selected P mark Q a.val ↔
        ∃ r, decode P mark (layout P a).1 (layout P a).2 = some r ∧ Q r := by
    simp only [selected,pick,dif_pos a.property]
  have no (a : {a : Answer // ¬good P (limbs a)}) : ¬ selected P mark Q a.val := by
    simp [selected,pick,a.property]
  simp only [yes,no,if_false,sum_const_zero,add_zero]
  rw [Equiv.sum_comp (layout P) (fun u =>
    if ∃ r, decode P mark u.1 u.2 = some r ∧ Q r then (1 : ℕ) else 0),Fintype.sum_sigma]
  simp only [fiber,mass,sum_mul]

def acceptance (P : Point) : ℚ :=
  (2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * P.K) : Nat) / 2^256

theorem const_fact : 2^Alt131.RAW * Alt131.base * 255^12 * Alt131.Q2 =
    Alt131.Z * (64 * 2^46 * 255^15 * 16773) := by decide +kernel

theorem Z_pos : 0 < Alt131.Z := by decide +kernel

theorem scale : (copies P : ℚ) / 2^256 = acceptance P / denom := by
  have c : (2^Alt131.RAW * Alt131.base * 255^12 * Alt131.Q2 : ℚ) =
      Alt131.Z * (64 * 2^46 * 255^15 * 16773) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) const_fact
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have z : (Alt131.Z : ℚ) ≠ 0 := by exact_mod_cast Z_pos.ne'
  simp only [acceptance,copies,denom,Point.K]
  push_cast
  rw [div_div,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(29 * (P.h : ℚ) * 2^256)) * c

private theorem prob_of_count {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P]
    {n : ℕ} (e : (∑ a, if P a then (1 : ℕ) else 0) = n) :
    pr P = (n : ℝ) / Fintype.card A := by
  rw [pr_card]
  rw [sum_boole,Nat.cast_id] at e
  rw [e]

theorem law (Q : Place → Prop) :
    pr (selected P mark Q) = ((acceptance P * mass Q / denom : ℚ) : ℝ) := by
  rw [prob_of_count _ (count P mark Q),show Fintype.card Answer = 2^256 from Fintype.card_fin _]
  have e : (mass Q : ℚ) * copies P / 2^256 = acceptance P * mass Q / denom := by
    rw [mul_div_assoc,scale P,←mul_div_assoc,mul_comm]
  rw [← e]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Rat.cast_div,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

#print axioms law
end
end Uniform2754.Calls.DigestP
