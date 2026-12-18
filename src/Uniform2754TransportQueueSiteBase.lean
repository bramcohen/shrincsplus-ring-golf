import Uniform2754TransportSwap
import Uniform2754TransportQueueSiteInputs
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (b c : Base)
def physical (v : Field → Half → Menu.Label) (r : Read Half) : Cell :=
  ⟨packet b v r, by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩

theorem physical_switch (v : Field → Half → Menu.Label) (r : Read Half) :
    physical c v r = switch b c (physical b v r) := by
  cases r with
  | quarter p i n => exact (switch_left b c (p,i,n)).symm
  | unary p j i d x =>
    symm
    apply switch_other
    intro a l h
    have e := Wire.Ring.unique (congrArg Fin.val h)
    have n := congrArg Wire.Ring.degree e
    have degree := congrArg Fin.val n
    change 7 = d.val at degree
    omega
  | half p i x y =>
    symm
    apply switch_other
    intro a l h
    have e := Wire.Ring.unique (congrArg Fin.val h)
    exact absurd (congrArg Wire.Ring.row e) (by simp [Wire.quarter,Wire.half])
  | owner p i x y =>
    symm
    apply switch_other
    intro a l h
    exact Wire.separate _ _ (congrArg Fin.val h)

theorem answer_switch (T : Table) (v : Field → Half → Menu.Label) (r : Read Half) :
    changeBase b c T (physical c v r) = T (physical b v r) := by
  rw [physical_switch b c v r]
  exact congrArg T (twice b c _)

variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
def reset (c : Base) (u : Setup K S) : Setup K S := {u with base := fun _ => c}
variable (ub : ∀ x, u.base x = b)
include ub
theorem reset_cell (x : K × Coord → Menu.Label) (r : Read Half) :
    (w.build a (reset c u)).cell x r = switch b c ((w.build a u).cell x r) := by
  let v := w.operand a u x
  change physical c v r = switch b c (physical (u.base x) v r)
  rw [ub,physical_switch b c]

theorem reset_same (x : K × Coord → Menu.Label) :
    Same ((w.build a (reset c u)).keys x) ((w.build a u).keys x) := by
  intro i j
  have eq := (twice b c).injective
  have e : (w.build a (reset c u)).cell x i = (w.build a (reset c u)).cell x j ↔
      (w.build a u).cell x i = (w.build a u).cell x j := by
    rw [reset_cell b c w a u ub,reset_cell b c w a u ub,eq.eq_iff]
  simpa only [Prefix.cell,Fin.mk.injEq] using e

theorem reset_trace (x : K × Coord → Menu.Label) :
    (w.build a (reset c u)).trace x = (w.build a u).trace x :=
  run_eq (reset_same b c w a u ub x) u.ctrl (u:=(w.build a (reset c u)).visible x)
    (v:=(w.build a u).visible x) (fun i => (w.visibleAt a (reset c u) x i).trans
      (w.visibleAt a u x i).symm) u.fuel u.start []

theorem reset_reduced (x : K × Coord → Menu.Label) (T : Table) (r : Read Half) :
    w.reducedAt a (reset c u) x (changeBase b c T) r = w.reducedAt a u x T r := by
  unfold reducedAt
  rw [reset_cell b c w a u ub]
  exact congrArg (fun z => label (T z)) (twice b c _)

variable [Fintype K]
omit [Fintype K] in
theorem reset_domain :
    w.domain a (reset c u) = w.domain a u := by
  have eq := congrArg Prod.snd (reset_trace b c w a u ub (original (w.build a u)))
  exact congrArg (fun l => (w.ordinary a l).toFinset) eq

omit [Fintype K] in
theorem reset_observes (x : K × Coord → Menu.Label) (T : Table) :
    w.observes a (reset c u) x (changeBase b c T) ↔ w.observes a u x T := by
  simp only [observes,reset_domain b c w a u ub,reset_reduced b c w a u ub]
  rfl

variable [DecidableEq K]
omit [Fintype K] [DecidableEq K] in
theorem reset_part (x : K × Coord → Menu.Label) :
    w.part a (reset c u) x = (w.part a u x).map (changeBase b c).toEmbedding := by
  ext T
  obtain ⟨T,rfl⟩ := (changeBase b c).surjective T
  rw [Finset.mem_map_equiv]
  simp only [part,Finset.mem_filter,Finset.mem_univ,true_and,reset_observes b c w a u ub,
    Equiv.symm_apply_apply]

theorem reset_event :
    w.event a (reset c u) = (w.event a u).map (changeBase b c).toEmbedding := by
  ext T
  obtain ⟨T,rfl⟩ := (changeBase b c).surjective T
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [event,Finset.mem_biUnion,part,Finset.mem_filter,Finset.mem_univ,true_and,reset_observes b c w a u ub]
  rfl

#print axioms reset_event
end
end Uniform2754.Menu.Transport.QueueSite.Layout
