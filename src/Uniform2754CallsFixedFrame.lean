import Uniform2754CallsTrial
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Stage mode pick blocked used)
open Hypertree (Path State Instructions)
open Retry (Frame)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : Instructions H addr)
    (h : State H) (j : ℕ)

def frameValue (stay : World → ℝ) (future : State H → World → ℝ) (a : Answer) (w : World) :=
  match pick d.mark a with
  | none => stay w
  | some s => if blocked (h.past j) s then stay w else payment d a s h j future w

theorem frameBound (a : Answer) (z : World) (locality : ∀ k,LocalNext d a k)
    (stay : World → ℝ) (future : State H → World → ℝ) (v u : ℝ)
    (hs : (𝔼 x,stay (mix addr (h.past j) z x)) ≤ v)
    (ih : ∀ b w,(𝔼 y, future b (mix addr (b.past (j+1)) w y)) ≤ u) :
    (𝔼 x,frameValue d h j stay future a (mix addr (h.past j) z x)) ≤
      𝔼 p, (((conditioned (h.past j) z d).plan j h).frame (a,p)).pay (fun _ => v) (fun _ => u) := by
  cases e : pick d.mark a with
  | none =>
    simpa only [frameValue,Digest.Plan.frame,Instructions.plan,mode,conditioned,e,Digest.route,
      Frame.pay,Fintype.expect_const] using hs
  | some s =>
    by_cases clean : blocked (h.past j) s
    · simpa only [frameValue,Digest.Plan.frame,Instructions.plan,mode,conditioned,e,Digest.route,
        clean,if_true,Frame.pay,Fintype.expect_const] using hs
    simp only [frameValue,e,if_neg clean]
    apply (continueBound d a s h j z locality future u ih).trans
    rw [trial d a s h j z u e clean]
    by_cases b : used (h.past j) s <;>
      simp only [Digest.Plan.frame,Instructions.plan,mode,conditioned,e,Digest.route,
        if_neg clean,b,if_true,if_false,Frame.pay,le_refl]
#print axioms frameBound
end
end Uniform2754.Calls.Fixed
