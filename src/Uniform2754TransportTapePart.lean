import Uniform2754TransportLoss
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2400000
section
variable (k l : Read Half → ℕ) (v u : Read Half → Option Label) (rs log : Tape)

theorem playback_sub :
    (run playback k v rs.length rs log).2 ⊆ log ++ rs := by
  induction rs generalizing log with
  | nil => simp [run]
  | cons i rs ih =>
    simp only [List.length_cons,run,playback,List.head?_cons,List.tail_cons]
    apply List.Subset.trans (ih _)
    split
    · intro a ha
      exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
    · simp

theorem playback_same
    (eq : ∀ i ∈ log ++ rs, ∀ j ∈ log ++ rs, k i = k j ↔ l i = l j) :
    (run playback k v rs.length rs log).2 = (run playback l u rs.length rs log).2 := by
  induction rs generalizing log with
  | nil => rfl
  | cons i rs ih =>
    have e : (lookup k i log).isSome = (lookup l i log).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [lookup_mem,lookup_mem,List.mem_map,List.mem_map]
      exact exists_congr fun j => and_congr_right fun hj =>
        eq j (List.mem_append_left _ hj) i (by simp)
    simp only [List.length_cons,run,playback,List.head?_cons,List.tail_cons,e]
    apply ih
    have sub : (if (lookup l i log).isSome then log else log ++ [i]) ++ rs ⊆ log ++ i :: rs := by
      split
      · intro a ha
        exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
      · simp
    exact fun a ha b hb => eq a (sub ha) b (sub hb)

#print axioms playback_same
end

variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K)
  (a c : K → Accepted) (s t : Setup K Tape) (rs : Tape)

def Plays (s : Setup K Tape) (rs : Tape) :=
  s.ctrl = playback ∧ s.start = rs ∧ s.fuel = rs.length

omit [Fintype K] [DecidableEq K] in
theorem plays_log (p : Plays s rs) :
    w.logAt a s s.fixed =
      (run playback ((w.build a s).keys (original (w.build a s)))
        ((w.build a s).visible (original (w.build a s))) rs.length rs []).2 := by
  change (run s.ctrl _ _ s.fuel s.start []).2 = _
  rw [p.1,p.2.1,p.2.2]
  rfl

omit [Fintype K] [DecidableEq K] in
theorem plays_sub (p : Plays s rs) : w.logAt a s s.fixed ⊆ rs := by
  rw [w.plays_log a s rs p]
  exact playback_sub _ _ rs []

def TapeKeys (rs : Tape) : Prop := ∀ y, ∀ r ∈ rs,
    (w.build a s).keys y r = (w.build c t).keys y r

theorem tape_log (ps : Plays s rs) (pt : Plays t rs)
    (keys : w.TapeKeys a c s t rs)
    {x} (hx : x ∈ box (w.build a s).excluded) (sel : original (w.build c t) = x) :
    w.logAt a s s.fixed = w.logAt c t t.fixed := by
  rw [w.plays_log a s rs ps,w.plays_log c t rs pt,sel]
  apply playback_same
  simp only [List.nil_append]
  intro i hi j hj
  have eq := w.same_keys a s (((w.build a s).clean _).mpr (admitted _))
    (((w.build a s).clean _).mpr hx) i j
  rw [eq,keys x i hi,keys x j hj]

set_option linter.constructorNameAsVariable false in
theorem tape_part (ps : Plays s rs) (pt : Plays t rs)
    (keys : w.TapeKeys a c s t rs) (addr : w.addr a = w.addr c)
    (cover : ∀ j, w.addr a j ∈ rs) {x} (hx : x ∈ box (w.build a s).excluded)
    (sel : original (w.build c t) = x) (U : Table) (obs : w.observes a s x U)
    (new : t.fixed = w.answer c t U) (y : K × Coord → Label) :
    w.part a s y = w.part c t y := by
  have hidden : w.hidden a = w.hidden c := by unfold Layout.hidden; rw [addr]
  have dom : w.domain a s = w.domain c t := by
    unfold domain ordinary
    rw [hidden,w.tape_log a c s t rs ps pt keys hx sel]
  have same (z) (V : Table) (r) (hr : r ∈ rs) :
      w.reducedAt a s z V r = w.reducedAt c t z V r :=
    congrArg (fun i => label (V i)) (Fin.ext (keys z r hr))
  have sub (r) (hr : r ∈ w.domain a s) : r ∈ rs :=
    w.plays_sub a s rs ps ((w.ordinary_iff a _ _).mp (List.mem_toFinset.mp hr)).1
  ext V
  simp only [part,mem_filter,mem_univ,true_and,observes,←dom,←addr,←hidden]
  apply and_congr
  · apply forall_congr'
    intro j
    rw [same y V _ (cover j)]
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    have ref : t.fixed r = w.reducedAt a s x U r := by
      rw [same x U r (sub r hr),new,answer,sel]
      rfl
    rw [same y V r (sub r hr),ref,obs.2 r hr]

#print axioms tape_part
end
end Uniform2754.Menu.Transport.QueueSite.Layout
