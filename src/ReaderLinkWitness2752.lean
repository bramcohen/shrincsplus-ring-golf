import ReaderLinkWhole2752

/-! ReaderLinkWitness2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Reader.PM (Tab)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Exposure
open PoolReadout (Basis secret tape)
variable {Ω V E K : Type} [Fintype Ω] [Fintype E] {D : Finset Query} {Q : ℕ}
    {a : Adversary size} {Y : Draw Ω Empty V (Q-6) D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout Y a sites E)
open OracleComp


open _root_.Alias29.Images.Pk (pkRootOf)

def frameKey (e : Frame (Basis a E) D) :=
  actualKey (secret e.1) (extend D ∅ e.2.2)

theorem frame_key (z : Ω × Half × Half) :
    frameKey (fullFrame u z) = drawKey Y z :=
  (all_key secret (u.index z).1 (lastTableAt Y z)).symm

variable (service : Ω → Service size K)
    (paid : {w // Y.usable w} → Half → Half → Records)

def candidate (e : Frame (Basis a E) D) (R : Records) : Prop :=
  ∃ (w : {w // Y.usable w}) (i j : Half), fullFrame u (w.val,i,j) = e ∧ paid w i j = R

def chooseRule (e : Frame (Basis a E) D) : Records :=
  if h : ∃ R, candidate u paid e R then h.choose else
    ⟨fun _ => 0, fun _ _ _ _ => none, fun _ _ _ => none, (0,0)⟩

def shared (z : Ω × Half × Half) :=
  Y.usable z.1 ∧ ∀ R, candidate u paid (fullFrame u z) R →
    R.Exception (wholeRead u service z)

theorem shared_population (cap : Q-6 ≤ 2^127) :
    (∑ w, ∑ i, ∑ j, ind (shared u service paid (w,i,j))) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  refine le_trans ?_ (whole_population u service (chooseRule u paid) cap)
  refine sum_le_sum fun w _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : shared u service paid (w,i,j)
  · have ex : ∃ R, candidate u paid (fullFrame u (w,i,j)) R :=
      ⟨paid ⟨w,h.1⟩ i j,⟨w,h.1⟩,i,j,rfl,rfl⟩
    have bad : wholeException u service (chooseRule u paid) (w,i,j) := by
      apply h.2
      rw [chooseRule,dif_pos ex]
      exact ex.choose_spec
    simp [ind,h,bad]
  · rw [show ind (shared u service paid (w,i,j)) = 0 by simp [ind,h]]
    unfold ind
    split <;> norm_num

theorem shared_key (valid : ∀ (w : {w // Y.usable w}) (i j : Half),
    drawKey Y (w.val,i,j) = pkRootOf (paid w i j).pair (paid w i j).keyC)
    (z : Ω × Half × Half) (R : Records) (h : candidate u paid (fullFrame u z) R) :
    drawKey Y z = pkRootOf R.pair R.keyC := by
  obtain ⟨w,i,j,eq,rfl⟩ := h
  rw [← frame_key u z,← eq,frame_key,valid w i j]

#print axioms frame_key
#print axioms shared_population
#print axioms shared_key
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
