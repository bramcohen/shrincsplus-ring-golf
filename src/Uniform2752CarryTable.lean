import Uniform2752CarryPath
import Uniform2752JoinTails

/-! The shortage tests and the offer scan can use the same table. Split
off the scan addresses only to bound exhaustion. The shortage event is
measured on the entire table and may involve those same addresses. -/

namespace Uniform2752.CarryPath
open Alias29.SignRetry Finset Uniform2752.CountScreen
open Uniform2753.CountScreen.Rates (loss bits)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
set_option autoImplicit false

variable {S : Type} {a i n : ℕ}

abbrev Raw := Fin (2^256)
abbrev Table (a : ℕ) := Fin a → Raw
abbrev Outside (q : Fin n ↪ Fin a) := {j : Fin a // j ∉ Set.range q} → Raw

private def word : Raw ≃ BitVec 256 :=
  ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

noncomputable def separate (q : Fin n ↪ Fin a) :
    Table a ≃ Outside q × (Fin n → BitVec 256) :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range q) (fun _ => Raw)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.ofInjective q q.injective).symm.arrowCongr word)))

theorem separate_apply (q : Fin n ↪ Fin a) (ω : Table a) :
    separate q ω = (fun j => ω j.val, fun t => BitVec.ofFin (ω (q t))) := rfl

/-- The initial state can use every word outside the offer addresses.
At position t the scan reads the answer at q t. -/
def stops (q : Fin n ↪ Fin a) (p : Policy i S) (init : Outside q → S) (ω : Table a) : Prop :=
  exhausted p.step n 14 (init fun j => ω j.val) (fun t => BitVec.ofFin (ω (q t))) = true

private theorem pr_exhausted (v : Visit S (BitVec 256)) (n k : ℕ) (s : S) :
    pr (fun tape => exhausted v n k s tape = true) =
      (Alias29.SignRetry.failure v n k s : ℝ) := by
  rw [pr_card, Alias29.SignRetry.failure, Fintype.expect_eq_sum_div_card,
    sum_boole, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- The strict exhaustion probability is unchanged by initializing from
any function of the words outside the scan. -/
theorem signer_probability (hi : i < 4) {c : ℕ} (hc : c < newCT i)
    (q : Fin n ↪ Fin a) (p : Policy i S) (init : Outside q → S) :
    pr (stops q p.signer init) = (baseline i c n 14 : ℝ) := by
  have eq (y : Outside q) :
      pr (fun tape => stops q p.signer init ((separate q).symm (y, tape))) =
        (baseline i c n 14 : ℝ) := by
    change pr (fun tape => exhausted p.signer.step n 14 (init (separate q ((separate q).symm (y, tape))).1)
      (separate q ((separate q).symm (y, tape))).2 = true) = _
    simp only [Equiv.apply_symm_apply]
    rw [pr_exhausted, p.signer_eq hi n 14 (init y) hc]
  rw [← pr_equiv (separate q).symm, pr, ex_prod]
  trans (𝔼 _ : Outside q, (baseline i c n 14 : ℝ))
  · exact expect_congr rfl fun y _ => eq y
  · simp

def share (i : ℕ) := (((data i).share / 10000 : ℚ) / 2 ^ bits i : ℚ)

/-- Charge a shortage and a scan failure only once each. Any unspent
part of the shortage allowance remains available as an additive reserve. -/
theorem combined (hi : i < 4) (hn : n = (data i).offers)
    (q : Fin n ↪ Fin a) (p : Policy i S) (init : Outside q → S)
    {short : Table a → Prop} {reserve : ℝ}
    (hs : pr short + reserve ≤ (loss i : ℝ)) :
    pr (fun ω => short ω ∨ stops q p init ω) + reserve ≤ (share i : ℝ) := by
  have hc := (Draw.widths i hi).2.2.2.2.1
  have scan : pr (stops q p init) ≤ (baseline i 0 n 14 : ℝ) := by
    rw [← signer_probability hi hc q p init]
    exact pr_mono fun _ => p.stops_strict _ _ _ _
  have bound := (Rat.cast_le (K := ℝ)).mpr (strict_bound hi hc)
  rw [Rat.cast_add, ← hn] at bound
  refine (add_le_add_left (pr_or short (stops q p init)) reserve).trans ?_
  rw [add_right_comm]
  exact (add_le_add hs scan).trans bound

open Uniform2752.JoinTails

/-- Fixed child-set shortages and exhaustion on the very same 256-bit
table. Only the addresses within the scan must be distinct from each
other. They can overlap any join test. The other-failure allowance is
left intact, including when some positions are omitted. -/
theorem fixed (j : Fin 3) (sites : Finset Site)
    (x : (s : sites) → Fixed j s.val.1 a)
    (q : Fin ((widths j).get 0) ↪ Fin a)
    (p : Policy (j.val + 1) S) (init : Outside q → S) :
    pr (fun ω => (∃ s, (x s).short ω) ∨ stops q p init ω) + 1 / 2^86 ≤
      (share (j.val + 1) : ℝ) := by
  refine combined (by omega) (root_offers j) q p init ?_
  have h := Fixed.any_short_le sites x (N := 2^256) (by decide)
  refine (add_le_add_left h _).trans ?_
  fin_cases j <;> norm_num [exponent, loss]

#print axioms separate_apply
#print axioms signer_probability
#print axioms combined
#print axioms fixed
end Uniform2752.CarryPath
