import Uniform2754TransportBottomDriverCoin
namespace Uniform2754.Compiler
open Uniform2754.Menu
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 550

variable {K A B : Type} (w : Layout K) (a c : K → Accepted)
    (u : Setup K A) (v : Setup K B) (x : K × Coord → Label)

theorem keeps_draw [Fintype K] [DecidableEq K] (U : Table) (m : MatchSlots a c)
    (ht : w.FromTable c v U) (sel : original (w.build c v) = x)
    (d : Fiber.Coins (Mids a)) (kept : Fiber.Kept (w.channelKey a u x) U d) :
    Retained w c v U (retainedDraw a d) := by
  intro o ho mid
  have seen := (examined_same a c m o).mpr ho
  let i : Mids a := ⟨o,seen,mid⟩
  have key : (w.build c v).cell (original (w.build c v)) (w.read o) =
      w.channelKey a u x i := by
    rw [sel]
    exact Fin.ext (mid_keys w a c u v m x o seen mid).symm
  have sv := w.saved_answer c v U ht ho
  unfold answer at sv
  rw [key] at sv
  rw [key,retainedDraw,dif_pos (show examined a o ∧ middle o from ⟨seen,mid⟩),← sv]
  exact congrArg extra (kept i)

open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Bottom.Active Finset
variable (m : Width) (pos : Place) (key : Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (T : Table) (out : Cursor (Owner m) (Book m)) (h : Success m pos key policy T fuel out)

set_option linter.constructorNameAsVariable false in
theorem replay_data (x : Owner m × Coord → Label)
    (hx : x ∈ box ((physicalLayout m pos).build (menusAt m pos key policy T fuel out h)
      (studyAt m pos key policy T fuel out h again fs)).excluded)
    (U : Table)
    (hu : U ∈ (physicalLayout m pos).historyPart (Bottom.base key T) T
      (control m pos (evidence policy T)) h.run again fs x ∩ surroundings T) :
    ∃ g : Success m pos key policy U fuel out,
      evidence policy U = evidence policy T ∧
      MatchSlots (menusAt m pos key policy T fuel out h) (menusAt m pos key policy U fuel out g) ∧
      original ((physicalLayout m pos).build (menusAt m pos key policy U fuel out g)
        (studyAt m pos key policy U fuel out g again fs)) = x := by
  have re := (law m pos key policy T fuel out h again fs (x:=x) hx).2 U
  rw [mem_inter,surroundings_mem] at re hu
  have g := (re hu).1
  have known := known_evidence policy U T hu.2
  refine ⟨g,known,?_⟩
  let w := physicalLayout m pos
  let b := Bottom.base key T
  let d := control m pos (evidence policy T)
  have reads := w.history_reads b T U d h.run again fs (x:=x)
  have bu := Bottom.base_eq key U T hu.2
  rw [historyPart,part,mem_filter] at reads hu
  unfold menusAt studyAt
  generalize g.run = completeU
  revert completeU
  rw [bu,known]
  intro gu
  exact ⟨w.history_match b T U d h.run gu again fs (reads hu.1),
    w.history_selected b T U d h.run gu again fs (reads hu.1)⟩

#print axioms replay_data
end
end Uniform2754.Compiler
