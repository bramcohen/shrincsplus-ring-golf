import Uniform2752ReaderAtoms
import Match_CodeWBase

/-! In the completed reader the independent tape belongs to the
exterior and is shared across all pairs. For one selected pair
the atom mass factors by exactly one uniform tape probability. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 400000
set_option exponentiation.threshold 10000

private theorem triple_atom {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] (p : ProbComp A) (r : ProbComp B) (s : ProbComp D)
    (a : A) (b : B) (d : D) :
    Pr[= (a,b,d) | (p >>= fun i => r >>= fun j => s >>= fun k => pure (i,j,k))] =
      (Pr[= a | p] * Pr[= b | r]) * Pr[= d | s] := by
  rw [probOutput_bind_eq_tsum, tsum_eq_single a]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single b]
    · rw [probOutput_bind_eq_tsum, tsum_eq_single d]
      · simp [probOutput_pure,mul_assoc]
      · intro k ne
        simp [probOutput_pure, Ne.symm ne]
    · intro j ne
      simp [ne]
  · intro i ne
    simp [ne]

theorem atom_split {q : ℕ} (g : Game Answer) (dd : ProbComp (Option Answer))
    (r : Starts) (H : DigTab) (d : Tape q) :
    Pr[= (r,H,d) | atomLaw q g dd] =
      (Pr[= r | tab (fun _ : ShrincsGolf.Message => (config g).r0Dist)] *
        Pr[= H | tab (fun _ : Salt × ShrincsGolf.Message => dd)]) *
      ENNReal.ofReal (((Fintype.card (Tape q) : ℚ)⁻¹ : ℚ) : ℝ) := by
  unfold atomLaw
  rw [triple_atom, Counter92.uniform, @probOutput_uniformSample _ (SampleableType.ofFintype (Tape q)),
    Rat.cast_inv, Rat.cast_natCast, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_natCast]

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]
    (C : (I × D) × J → Type) [∀ z, Fintype (C z)]
    (L : I × J → Type) [∀ z, Fintype (L z)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))

theorem shared_tape (P : ∀ e j, C (e,j) → Prop) (R : ∀ i j, L (i,j) → Prop) (d₀ : D)
    (eq : ∀ i d j c, P (i,d) j c ↔ R i j (index i d j c) ∧ d = d₀) :
    umean J (fun j => umean (I × D) (fun e => umean (C (e,j))
      (fun c => if P e j c then 1 else 0))) =
    umean J (fun j => umean I (fun i => umean (L (i,j))
      (fun c => if R i j c then 1 else 0))) * (Fintype.card D : ℚ)⁻¹ := by
  rw [← umean_mul_right]
  refine umean_congr fun j => ?_
  rw [umean_prod, ← umean_mul_right]
  refine umean_congr fun i => ?_
  let m := umean (L (i,j)) (fun c => if R i j c then 1 else 0)
  calc
    _ = umean D (fun d => if d = d₀ then m else 0) := by
      refine umean_congr fun d => ?_
      by_cases h : d = d₀
      · rw [if_pos h]
        unfold m
        rw [← umean_equiv (index i d j) (fun c => if R i j c then 1 else 0)]
        exact umean_congr fun c => by simp [eq, h]
      · rw [if_neg h]
        simp only [eq, h, and_false, if_false, umean, sum_const_zero, zero_div]
    _ = _ := by simp [umean, m, div_eq_mul_inv]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
