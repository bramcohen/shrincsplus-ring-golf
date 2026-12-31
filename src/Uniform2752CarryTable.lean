import Uniform2752CarryPath
import Uniform2752JoinTails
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
def stops (q : Fin n ↪ Fin a) (p : Policy i S) (init : Outside q → S) (ω : Table a) : Prop :=
 exhausted p.step n 14 (init fun j => ω j.val) (fun t => BitVec.ofFin (ω (q t))) = true
private theorem pr_exhausted (v : Visit S (BitVec 256)) (n k : ℕ) (s : S) :
  pr (fun tape => exhausted v n k s tape = true) =
   (Alias29.SignRetry.failure v n k s : ℝ) := by
 rw [pr_card, Alias29.SignRetry.failure, Fintype.expect_eq_sum_div_card,
  sum_boole, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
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
open Uniform2752.JoinTails
#print axioms signer_probability
end Uniform2752.CarryPath
