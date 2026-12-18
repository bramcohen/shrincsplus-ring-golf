import Uniform2754Calls
import Uniform2754Search

/-! Transfer the independent-list prices to a stopped physical trace.
On shortage or collision charge the entire search against the bad-event mass. -/
namespace Uniform2754.Calls
open Alt131 (mF SrN pL)
open Uniform2754.Signing ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

def shape : Width → Shp
  | .w16 => Owner.shape4 | .w32 => Owner.shape5 | .w64 => Owner.shape6

theorem profile_eq (w : Width) :
    limits w = (Shortage.profile w.owners).map Prod.snd ∧
    (shape w).cap = mF ∧ (limits w).length = w.row + 5 := by
  cases w <;> decide +kernel

variable {N V Ω : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype Ω] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
        ((2^24 / 131 * 3175861515109864899717998550155069 : ℕ) : ℝ) / Alias29.SearchCost.Tt)

include bal hx in
theorem weighted (w : Width) :
    Weighted.offered π res Owner.ftsWeight acc R (shape w) (limits w).length +
      Shortage.bill w.owners * R ^ (722181 + cost (search w)) ≤
        (Sr 0 : ℝ) * R ^ feeAt w := by
  have sr : (Sr 0 : ℝ) = 11938438556 / 10^10 := by norm_num [Sr,SrN]
  rw [sr]
  cases w with
  | w16 => exact Owner.price4 π res acc bal hx
  | w32 => exact Owner.price5 π res acc bal hx
  | w64 => exact Owner.price6 π res acc bal hx

abbrev Tape (N V : Type) (w : Width) :=
  Orc N V (shape w) × (Inp N (shape w) → V)

variable {w : Width}

def needed (p : Tape N V w) :=
  let j := tries acc p.2 (lst π res (shape w) p.1)
  j + Weighted.work π res Owner.ftsWeight (shape w) (limits w).length j p.1

include bal hx in
/-- Use any joint sample space, provided the indexed tape has the uniform
marginal. No restriction on the physical work on bad tapes beyond the
deterministic trace and offer caps. -/
theorem transfer (visit : Ω → Visit w) (tape : Ω → Tape N V w) (bad : Ω → Bool)
    (uniform : ∀ g : Tape N V w → ℝ, (𝔼 a, g (tape a)) = 𝔼 p, g p)
    (good : ∀ a, bad a = false →
      Goodn π res (shape w) (tape a).1 ∧ (visit a).work ≤ needed π res acc (tape a))
    (loss : (𝔼 a, if bad a then (1 : ℝ) else 0) ≤ Shortage.bill w.owners) :
    (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w := by
  let g : Tape N V w → ℝ := fun p =>
    if Goodn π res (shape w) p.1 then R ^ needed π res acc p else 0
  let m := 722181 + cost (search w)
  have h (a : Ω) : R ^ (visit a).work ≤ g (tape a) + (if bad a then 1 else 0) * R ^ m := by
    cases ha : bad a with
    | false =>
      obtain ⟨hg, hw⟩ := good a ha
      simpa [g,hg] using pow_le_pow_right₀ rate_one hw
    | true =>
      have p : 0 ≤ g (tape a) := by
        unfold g
        split
        · exact pow_nonneg (zero_le_one.trans rate_one) _
        · exact le_rfl
      have q : (visit a).work ≤ m := by
        unfold m
        rw [add_comm]
        exact (visit a).work_le
      simp only [if_true,one_mul]
      exact (pow_le_pow_right₀ rate_one q).trans (le_add_of_nonneg_left p)
  refine le_trans ?_ (weighted π res acc bal hx w)
  refine (Finset.expect_le_expect (s := Finset.univ) fun a _ => h a).trans ?_
  rw [expect_add_distrib,uniform g,←expect_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right loss
    (pow_nonneg (zero_le_one.trans rate_one) _))

def prob (e : Ω → Bool) := 𝔼 a, if e a then (1 : ℝ) else 0

theorem failure_le (w : Width) (failed bad miss refused : Ω → Bool)
    (cover : ∀ a, failed a → bad a ∨ miss a ∨ refused a)
    (loss : prob bad ≤ Shortage.bill w.owners)
    (hm : prob miss ≤ (1 - Offer.hit) ^ mF)
    (hr : prob refused ≤ Offer.refuse ^ 14) :
    prob failed ≤ (pL 0 : ℝ) := by
  have hw : w.owners = 16 ∨ w.owners = 32 ∨ w.owners = 64 := by cases w <;> decide
  refine le_trans ?_ ((add_le_add (add_le_add loss hm) hr).trans (Offer.failure _ hw).1)
  unfold prob
  rw [← expect_add_distrib,← expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  have h := cover a
  split_ifs <;> first | norm_num1; done | tauto

/-- Remaining fresh stages after a successful owner search. -/
def upperStages (u : ℚ) :=
  Sr 1 * zT 0 * (Sr 2 * zT 1 * (Sr 3 * zT 2 * zT 3 + f 3 * u) + f 2 * u) + f 1 * u

theorem fresh_charge (visit : Ω → Visit w) (extra : Ω → ℕ) (failed : Ω → Bool)
    (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w)
    (hf : prob failed ≤ (pL 0 : ℝ))
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    stage visit extra failed s u ≤ ((z w.row * fresh u : ℚ) : ℝ) := by
  have hi : w.row < 4 := by cases w <;> decide
  have hz : 0 ≤ (z w.row : ℝ) :=
    (pow_nonneg (zero_le_one.trans rate_one) _).trans (row_bound _ (by omega))
  have hp : 0 ≤ (Sr 0 : ℝ) := by exact_mod_cast zero_le_one.trans (signs.1 0 (by decide)).1
  refine (stage_le visit extra failed he hm hf hs (by exact_mod_cast hu : 0 ≤ (u : ℝ))).trans ?_
  change _ ≤ ((z w.row * (Sr 0 * upperStages u + f 0 * u) : ℚ) : ℝ)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc hp) le_rfl) hz

#print axioms transfer
#print axioms failure_le
#print axioms fresh_charge
end
end Uniform2754.Calls
