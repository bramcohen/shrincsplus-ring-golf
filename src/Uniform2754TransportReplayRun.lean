import Uniform2754TransportWalk
import Uniform2754TransportQueueSiteTrial
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {K S : Type} (w : Layout K) (t : K → Winner) (u : Setup K S)
  (x : K × Coord → Label) (U : Table)

theorem clean_both (reads : w.Reads (accepted t) u x U)
    (hx : ∀ j, (marks (accepted t) j).ok (x j))
    (k : K) (s : State) (v : s.Valid)
    (sub : s.history ⊆ (t k).toAttempt.final.history) :
    (t k).chains.Clean s ∧ (w.chains U (u.base x) k).Clean s := by
  let a := accepted t
  have qsub (b c) : side (s.low b) c ⊆ side ((a k).low b) c :=
    fun i hi => ((t k).valid.ext b c i).mp (sub ((v.ext b c i).mpr hi))
  have hsub (b) : (s.low b).examined ⊆ ((a k).low b).examined :=
    fun i hi => ((t k).valid.mid b i).mp (sub ((v.mid b i).mpr hi))
  have qnd (b c) : (side (s.low b) c).Nodup := by
    cases c
    · exact (v.child b).valid.l
    · exact (v.child b).valid.r
  have hnd (b) : (s.low b).examined.Nodup :=
    (List.nodup_append'.mp (v.child b).valid.once).1
  have hinj (b) : ∀ i ∈ (s.low b).examined, ∀ j ∈ (s.low b).examined,
      ((a k).halves b).atDegree 0 i = ((a k).halves b).atDegree 0 j → i = j :=
    fun i hi j hj e => ((a k).h b).clean _ (List.mem_toFinset.mpr (hsub b hi)) _
      (List.mem_toFinset.mpr (hsub b hj)) e
  constructor
  · constructor
    · intro b c
      apply Chains.scans _ _ (qnd b c)
      intro i hi j hj e
      exact ((a k).q b c).clean _ (List.mem_toFinset.mpr (qsub b c hi)) _
        (List.mem_toFinset.mpr (qsub b c hj)) e
    · exact fun b => Chains.scans _ _ (hnd b) (hinj b)
  · constructor
    · intro b c
      apply Chains.scans _ _ (qnd b c)
      intro i hi j hj e
      have l := w.transformed_q a u x U reads k b c i (qsub b c hi) 0
      have r := w.transformed_q a u x U reads k b c j (qsub b c hj) 0
      have eq := (l.symm.trans e).trans r
      rw [quarter_val _ _ _ _ _ _ (qsub b c hi),quarter_val _ _ _ _ _ _ (qsub b c hj)] at eq
      have mark := (marks a (k,.inl (b,c,0))).ok_iff (x (k,.inl (b,c,0)))
      exact (((a k).q b c).renamed (d:=0) (by decide) (mark.mp (hx _))
        (List.mem_toFinset.mpr (qsub b c hi)) (List.mem_toFinset.mpr (qsub b c hj))).mp eq
    · intro b
      apply Chains.scans _ _ (hnd b)
      intro i hi j hj e
      have l := w.transformed_h a u x U reads k b i (hsub b hi) 0
      have r := w.transformed_h a u x U reads k b j (hsub b hj) 0
      exact hinj b i hi j hj ((l.symm.trans e).trans r)

theorem replay_run (reads : w.Reads (accepted t) u x U)
    (hx : ∀ j, (marks (accepted t) j).ok (x j)) (k : K) :
    (w.chains U (u.base x) k).run (t k).stop (t k).fuel = (t k).toAttempt.final :=
  Chains.replay (t k).chains (t k).stop _ _ _ (fun _ _ _ => rfl)
    (w.clean_both t u x U reads hx k) _ _ State.initial rfl

#print axioms replay_run
end
end Uniform2754.Menu.Transport.QueueSite.Layout
