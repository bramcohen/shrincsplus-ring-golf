import Uniform2752ReaderHitGroups
import Uniform2752ReaderUniformLaw

/-! A reversible edit of a missing value preserves a group if it fixes
the initial state and each earlier transition on the original walk.
The compared bids need only agree on their row and gate. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {W D S : Type} (machine : W → PublicRun D S) (labels : W → D → Label)

theorem run_eq (w v : W) (n : ℕ)
    (start : (machine v).initial = (machine w).initial)
    (step : ∀ k < n, let state := (machine w).run (labels w) k
      (machine v).step (labels v) state = (machine w).step (labels w) state) :
    (machine v).run (labels v) n = (machine w).run (labels w) n := by
  induction n with
  | zero => simp only [PublicRun.run, start]
  | succ k ih =>
    rw [PublicRun.run, PublicRun.run, ih (fun j hj => step j (by omega))]
    exact step k (by omega)

variable [Fintype W] {n : ℕ} (b : W → Fin n → Bid)
    {T : Fin n → Type} (tag : ∀ i, W → T i)
    {V : Type} [Fintype V] [DecidableEq V]

theorem peer_moves (i : Fin n) (w : W) (obs : W → V) (move : V → V → W → W)
    (edit : ∀ v ∈ peers b tag i w, ∀ y,
      let z := move (obs v) y v
      obs z = y ∧ move y (obs v) z = v ∧
      (machine z).initial = (machine v).initial ∧
      (∀ k < i.val, let state := (machine v).run (labels v) k
        (machine z).step (labels z) state = (machine v).step (labels v) state) ∧
      ((machine z).run (labels z) i.val = (machine v).run (labels v) i.val →
        tag i z = tag i v ∧ (b z i).row = (b v i).row ∧ (b z i).active = (b v i).active)) :
    UniformOn (peers b tag i w) obs := by
  refine UniformOn.of_moves _ _ move ?_ ?_
  · intro x y v hv e
    subst x
    obtain ⟨out,_,start,step,same⟩ := edit v hv y
    obtain ⟨ht,hr,ha⟩ := same (run_eq machine labels v _ i.val start step)
    refine ⟨?_,out⟩
    unfold peers at hv ⊢
    rw [mem_bucket] at hv ⊢
    refine Eq.trans ?_ hv
    exact Prod.ext ht (Prod.ext hr ha)
  · intro x y v hv e
    subst x
    exact (edit v hv y).2.1

end
end Uniform2754.Compiler.Tape.ReaderService.Account
