import Uniform2752RetrySparse
import Uniform2754ChainServiceNewCensus

/-! `Plan.sparse` of the 2,753 route (`Uniform2754ChainServiceNewSparse`, second section) for the
retry table `Uniform2752RetrySparse`: a draw whose fresh answers retry with probability at most
`fraction` has skip mass at most `1 - 1/120000` and retry mass at most `1/10^10` (`Sparse`).

Repairs against the private file (older toolchain): the skip-mass cast is pushed explicitly, the
`Rat` order is closed by `norm_num`, and the `let`-bound `accepts`/`reuse` of the case split are
written out, so that `cases` can generalise the `mode`.  The constants `fraction`, `spent`
(`Alt131.Z1`, `Z3`, `acceptance`) are those of the 2,753 route and are checked by `bounds`. -/
namespace Uniform2754.Calls.Digest.Plan
open Uniform2752.RetrySparse (restart Sparse)
open Uniform2754.Signing (acceptance)
open Alias29.U2754.Digest (Answer)
open Alt131 (Z1 Z3)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option Elab.async false

def fraction : ℚ := 1/200000
def spent (j : ℕ) : ℚ := acceptance*fraction + acceptance*(j*(6/Z3)*(6/Z1)/512)
private theorem bounds : ∀ j < 26, Retry.skipMass j ≤ 1-1/120000 ∧
    spent j ≤ 1/10000000000 := by decide +kernel

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Plan H Ω)

def rareFresh : Prop :=
  ∀ a w, mode p.mark p.past a = .fresh w →
    (𝔼 x, if (p.play a x).retry.isSome then (1:ℝ) else 0) ≤ (fraction : ℝ)

theorem sparse (len : p.past.length < 26) (good : p.rareFresh) : Sparse p.frame := by
  constructor
  · rw [skip_eq]
    refine (skipped p.mark p.past).trans ?_
    have h := (Rat.cast_le (K := ℝ)).mpr (bounds _ len).1
    push_cast at h
    exact h
  have nn : 0 ≤ (fraction:ℝ) := Rat.cast_nonneg.mpr (by unfold fraction; norm_num)
  have one (a : Answer) : (𝔼 x, restart (p.frame (a,x))) ≤
      (if selected p.mark (fun _ => True) a then (1:ℝ) else 0) * (fraction:ℝ) +
        (if mode p.mark p.past a = .old then 1 else 0) := by
    have left : 0 ≤ (if selected p.mark (fun _ => True) a then (1:ℝ) else 0) * (fraction:ℝ) :=
      mul_nonneg (by split <;> norm_num) nn
    cases e : mode p.mark p.past a with
    | skip =>
      simp only [frame,e,restart,Fintype.expect_const]
      exact add_nonneg left (by split <;> norm_num)
    | old =>
      rw [if_pos e]
      refine le_trans ?_ (le_add_of_nonneg_left left)
      exact ex_le_const fun x => by simp only [frame,e,restart];split <;> norm_num
    | fresh w =>
      obtain ⟨s,pick,_,_,_⟩ := (new_cases p.mark p.past a w).mp e
      rw [if_pos (show selected p.mark (fun _ => True) a from ⟨s,pick,trivial⟩),one_mul]
      refine le_trans ?_ (le_add_of_nonneg_right (by split <;> norm_num))
      simpa only [frame,e,restart] using good a w e
  rw [ex_prod]
  refine (expect_le_expect (s:=univ) (fun a _ => one a)).trans ?_
  rw [expect_add_distrib,←expect_mul]
  change pr (selected p.mark (fun _ => True)) * (fraction:ℝ) +
    pr (fun a => mode p.mark p.past a = .old) ≤ _
  rw [accepted]
  refine (add_le_add le_rfl (old p.mark p.past)).trans ?_
  have z := (Rat.cast_le (K:=ℝ)).mpr (bounds _ len).2
  simpa only [spent,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat] using z

#print axioms sparse
end
end Uniform2754.Calls.Digest.Plan
