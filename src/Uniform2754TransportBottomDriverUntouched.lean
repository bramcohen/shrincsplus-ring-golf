import Uniform2754TransportBottomDriverAgrees
import Uniform2754TransportBottomDriverReplay
namespace Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option exponentiation.threshold 550
set_option linter.constructorNameAsVariable false

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K)
    (b : Base) (T U : Table) (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A}
    {choose : A → K → Menu.Half × Menu.Half}
    (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))

def AgreesOff (a : K → Accepted) {B : Type} (u : Setup K B) :=
  ∀ k, ¬vacant w a u k → U k = T k

theorem untouched (safe : AgreesOff w T U (w.menus b T d g) (w.summary b T d g again fs)) :
    U ∈ w.historyPart b T d g again fs
      (original (w.build (w.menus b T d g) (w.summary b T d g again fs))) ∩ surroundings T := by
  let a := w.menus b T d g
  let u := w.summary b T d g again fs
  let x := original (w.build a u)
  have keep (r) (hr : w.legitimate a r) :
      w.reducedAt a u x U r = w.reducedAt a u x T r :=
    congrArg Menu.label (safe _ (fun e => e.2 r hr rfl))
  let win := w.projected_win b T d g
  let schedule := w.history b T d g again fs
  have obs : w.observes a u x T :=
    w.observed_start T b _ win schedule (fallback T b)
  simp only [mem_inter,surroundings_mem,historyPart,part,mem_filter,mem_univ,true_and]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    exact (keep _ (.inl ⟨_,chosen_examined a j,rfl⟩)).trans (obs.1 j)
  · intro r hr
    have hm := ((w.ordinary_iff a _ r).mp (List.mem_toFinset.mp hr)).1
    have mem := w.plays_sub a u schedule.reads ⟨rfl,rfl,rfl⟩ hm
    have ok : w.legitimate a r := w.valid_script _ _ _ (schedule.order.mem_iff.mp mem)
    exact (congrArg (output (w.hidden a) r) (keep r ok)).trans (obs.2 r hr)
  · intro k hk
    exact safe k (fun h => hk h.1)

#print axioms untouched
end
end Uniform2754.Compiler.Tape

