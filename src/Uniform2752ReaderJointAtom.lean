import Uniform2752ReaderSharedTape
import ReaderCompletionCount2752

/-! Reduce the one-pair hypothesis of routedReader to the tag, starts
and options marginal before the shared tape. The tag identifies the
original key, including for keys outside the positive support. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Machine.Completion (onePair)
open ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 400000
set_option exponentiation.threshold 10000

variable {K I J B : Type} [DecidableEq K] [Fintype I] [Fintype J] {q : ℕ}
    (C : (I × Tape q) × J → Type) [∀ z, Fintype (C z)]
    (L : I × J → Type) [∀ z, Fintype (L z)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))
    (key : ∀ e j, C (e,j) → K) (tag : ∀ e j, C (e,j) → Option B)
    (obs : ∀ e j, C (e,j) → ReaderAtom q)
    (tag₀ : ∀ i j, L (i,j) → Option B) (obs₀ : ∀ i j, L (i,j) → Starts × DigTab)
    (tagKey : B → K) (w : B → ℚ)
    (respects : ∀ e j c b, tag e j c = some b → key e j c = tagKey b)
    (tag_at : ∀ i d j c, tag (i,d) j c = tag₀ i j (index i d j c))
    (obs_at : ∀ i d j c, let z := obs₀ i j (index i d j c);
      obs (i,d) j c = (z.1,z.2,d))

include respects tag_at obs_at in
theorem joint_atom (k : K) (b : B) (g : Game Answer) (dd : ProbComp (Option Answer))
    (base : ∀ r H,
      castQ (onePair L (fun i j c => tag₀ i j c = some b ∧ obs₀ i j c = (r,H))) ≤
        castQ (w b) * (Pr[= r | tab (fun _ : ShrincsGolf.Message => (config g).r0Dist)] *
          Pr[= H | tab (fun _ : Salt × ShrincsGolf.Message => dd)]))
    (v : ReaderAtom q) :
    castQ (onePair C (fun e j c => key e j c = k ∧ tag e j c = some b ∧ obs e j c = v)) ≤
      castQ (if tagKey b = k then w b else 0) * Pr[= v | atomLaw q g dd] := by
  obtain ⟨r,H,d⟩ := v
  let P := fun e j c => key e j c = k ∧ tag e j c = some b ∧ obs e j c = (r,H,d)
  change castQ (onePair C P) ≤ _
  by_cases hit : tagKey b = k
  · let R := fun i j c => tag₀ i j c = some b ∧ obs₀ i j c = (r,H)
    have eq : onePair C P = onePair L R * (Fintype.card (Tape q) : ℚ)⁻¹ := by
      refine shared_tape C L index P R d ?_
      intro i t j c
      have tag_eq := tag_at i t j c
      have atom := obs_at i t j c
      dsimp only [P, R]
      rw [atom, Prod.mk.injEq, Prod.mk.injEq]
      have mk : ∀ a : Starts × DigTab, a = (r,H) ↔ a.1 = r ∧ a.2 = H :=
        by rintro ⟨x,y⟩; simp
      rw [mk]
      constructor
      · rintro ⟨_,ht,hr,hH,hd⟩
        exact ⟨⟨tag_eq.symm.trans ht,hr,hH⟩,hd⟩
      · rintro ⟨⟨ht,hr,hH⟩,hd⟩
        have hb := tag_eq.trans ht
        exact ⟨(respects _ _ _ _ hb).trans hit,hb,hr,hH,hd⟩
    have nn : 0 ≤ onePair L R := umean_nonneg fun _ => umean_nonneg fun _ =>
      umean_nonneg fun _ => by split <;> norm_num
    rw [eq, if_pos hit, atom_split, ← mul_assoc]
    unfold castQ
    rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr nn)]
    exact mul_le_mul' (base r H) le_rfl
  · have no (e j c) : ¬ P e j c := by
      rintro ⟨hk,ht,_⟩
      exact hit ((respects _ _ _ _ ht).symm.trans hk)
    have empty : onePair C P = 0 := by simp [onePair, umean, no]
    rw [empty]
    simp [castQ]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
