import Uniform2752DigestLayout
import Alias29PortProb

/-! Unconditional probabilities for one uniform 256-bit message
answer. Each retained packet has exactly one matching mark, even if
the mark is chosen using every field of that packet. -/
namespace Uniform2752.Digest
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (X Route Ranks)
open Finset ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

abbrev Mark := Packet → Token

def pick (mark : Mark) (a : BitVec 256) : Option Place :=
  if h : good a then
    let u := layout ⟨a,h⟩
    if u.2 = mark u.1 then some u.1.1 else none
  else none

def selected (mark : Mark) (P : Place → Prop) (a : BitVec 256) :=
  ∃ s, pick mark a = some s ∧ P s

def mass (P : Place → Prop) := ∑ s : Place, if P s then rawMass s else 0
def copies : ℕ := 197 * 64 * 2^46 * 255^15 * 16773

/-- Convert a sum of rectangle multiplicities into a probability.
The denominator includes answers failing the initial limb tests. -/
def chance (m : ℕ) : ℚ := (m * copies : ℕ) / 2^256

def acceptance := chance (512 * (512 * (29*4992*2160)))
def lastMax := chance (512 * (512 * 813696))
def reuse := chance (512 * 828)

theorem acceptance_eq :
    acceptance = (2^81 * 39 * 135 * 255^15 * 16773 * 5713 : ℕ) / 2^256 := by decide +kernel

variable (mark : Mark)

theorem count (P : Place → Prop) :
    (∑ a, if selected mark P a then (1 : ℕ) else 0) = mass P * copies := by
  let indicator (u : Packet × Token) : ℕ := if u.2 = mark u.1 ∧ P u.1.1 then 1 else 0
  have yes (a : Accepted) : (if selected mark P a.val then (1 : ℕ) else 0) =
      indicator (layout a) := by
    simp only [selected, pick, dif_pos a.property, indicator]
    by_cases e : (layout a).2 = mark (layout a).1 <;> simp [e]
  have no (a : {a // ¬ good a}) : ¬ selected mark P a.val := by
    simp [selected, pick, a.property]
  have one (u : Packet) : (∑ t, indicator (u,t)) = if P u.1 then 1 else 0 := by
    by_cases h : P u.1 <;> simp [indicator,h]
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  simp only [yes, no, if_false, sum_const_zero, add_zero]
  rw [Equiv.sum_comp layout indicator, Fintype.sum_prod_type]
  simp only [one, Fintype.sum_sigma, mass, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : P s
  · simp only [h, if_true, sum_const, card_univ, smul_eq_mul, mul_one, Choice, Route,
      Ranks, Fintype.card_prod, Fintype.card_fin, copies]
    ring
  · simp [h]

theorem law (P : Place → Prop) :
    pr (selected mark P) = (chance (mass P) : ℝ) := by
  have eq := count mark P
  rw [sum_boole, Nat.cast_id] at eq
  have size : Fintype.card (BitVec 256) = 2^256 := by
    let e : BitVec 256 ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [pr_card, eq, size, chance]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]

theorem accepted : pr (selected mark (fun _ => True)) = (acceptance : ℝ) := by
  rw [law]
  simp only [mass, if_true, Alias29.raw_total, X, Fintype.card_fin, acceptance]

theorem last (y : S3) : pr (selected mark (fun s => s.2.2.2 = y)) =
    (chance (512 * (512 * (if y.val < 312 then 741440 else 813696))) : ℝ) := by
  have row : (∑ x : Fin 992, multiplicity x y) =
      if y.val < 312 then 741440 else 813696 := by
    refine (Alias29.row_sum id y).trans ?_
    split <;> decide
  rw [law, ← row]
  simp only [mass, Place, S0, S1, S2, S3, rawMass, Fintype.sum_prod_type]
  simp [X, ← mul_sum]

/-- Pre-exclusion mass at each last coordinate. The largest row
controls the non-skip floor. The smallest quantifies the mass of one
unusable coordinate if the visit table is held fixed. -/
theorem last_bounds (y : S3) :
    ((313/10^10 : ℚ) : ℝ) ≤ pr (selected mark (fun s => s.2.2.2 = y)) ∧
    pr (selected mark (fun s => s.2.2.2 = y)) ≤ (lastMax : ℝ) := by
  rw [last]
  constructor <;> apply Rat.cast_le.mpr <;> split <;> decide +kernel

theorem suffix (q : S1 X) : pr (selected mark (fun s => s.2 = q)) =
    (chance (512 * multiplicity q.1 q.2.2) : ℝ) := by
  rw [law]
  let f (s : S1 X) := if s = q then multiplicity s.1 s.2.2 else 0
  have e : mass (fun s => s.2 = q) = ∑ s : Place, f s.2 := by
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s.2 = q <;> simp [f, rawMass, h]
  rw [e, Fintype.sum_prod_type]
  simp [f,X]

#print axioms acceptance_eq
#print axioms count
#print axioms law
#print axioms accepted
#print axioms last
#print axioms last_bounds
#print axioms suffix
end
end Uniform2752.Digest
