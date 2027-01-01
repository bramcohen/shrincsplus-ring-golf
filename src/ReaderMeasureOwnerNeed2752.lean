import ReaderMeasureKept2752
import ReaderMeasureProcedure2752

/-! Original live positions determine the same live positions on replay.
ReaderMeasureSpace2752, Computing the common retained record. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
attribute [local irreducible] layoutDeep

variable (R : MachineState → ℕ → Prop) {h g : Hash} {s : MachineState} {i : ℕ}

theorem live_iff (keep : Retained R h g s) : Live R h s i ↔ Live R g s i := by
  refine ⟨?_,live_back R keep⟩
  intro on j hj
  have same := keep j (fun k hk => on k (lt_trans hk hj))
  exact ⟨fun hit => (on j hj).1 ((hit_iff same).mpr hit),
    fun t k e => (on j hj).2 t k ((prefix_iff same).mpr e)⟩

def touched (h : Hash) (s : MachineState) (q : Query) :=
  ∃ i, Live R h s i ∧ q ∈ reads h s i

theorem touched_eq (keep : Retained R h g s) : touched R h s = touched R g s := by
  funext q
  apply propext
  refine exists_congr fun i => ?_
  rw [← live_iff R keep]
  refine and_congr_right fun l => ?_
  have e : reads h s i = reads g s i := same_reads _ (keep i l)
  rw [e]

variable {D : Finset Query} (p : P) (start : MachineState) (x y : D → Ans)

def need (d : D) :=
  let b := (layoutDeep D).leaf.block p
  ∃ j, b j = d ∧ touched R (extend (D := D) p (fun k => x (b k))) start d.val

theorem keep_need (K : D → Prop) (incl : ∀ d, need R p start x d → K d) :
    observed R p start K x :=
  fun i live j hit => incl _ ⟨j,rfl,i,live,hit⟩

theorem need_same (agree : ∀ d, need R p start x d → x d = y d) :
    need R p start x = need R p start y := by
  let b := (layoutDeep D).leaf.block p
  have keep : Retained R (extend (D := D) p (fun j => x (b j)))
      (extend (D := D) p (fun j => y (b j))) start := by
    intro i live
    apply Letters.same
    exact fun j hit => agree _ ⟨j,rfl,i,live,hit⟩
  funext d
  unfold need
  dsimp only
  rw [touched_eq R keep]

#print axioms live_iff
#print axioms touched_eq
#print axioms keep_need
#print axioms need_same
end
end Uniform2752.Reader.Prep.Measure.Owner
