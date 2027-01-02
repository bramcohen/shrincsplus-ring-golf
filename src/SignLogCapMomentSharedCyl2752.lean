import SignLogCapMomentSharedEnds2752
import SignLogCapMomentCylinder2752

/-! Transfer of shared stage observations. See docs/reduction/SharedReplayStageCylinder2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Chain

/-- A first stop already within the compared portion is determined by that portion. -/
theorem firstAfter_agree_of_run {X St : Type} {run : X → ℕ → St}
    {P : ℕ → St → Prop} {a T : ℕ} {x y : X}
    (hit : ∃ m, a ≤ m ∧ P m (run x m))
    (within : firstAfter run P a x ≤ T) (agree : ∀ m ≤ T, run x m = run y m) :
    firstAfter run P a x = firstAfter run P a y := by
  unfold firstAfter at within ⊢
  rw [dif_pos hit] at within
  obtain ⟨hy, same⟩ := Cuts.find_agree hit within fun m hm =>
    and_congr Iff.rfl (by rw [agree m hm])
  rw [dif_pos hit, dif_pos hy, same _]

/-- Agreement through the current stage start pins all earlier first stops. -/
theorem stageEnd_agree_of_run {X St : Type} {run : X → ℕ → St}
    {e0 : X → ℕ} {Stop : ℕ → ℕ → St → Prop} {x y : X} {n T : ℕ}
    (same0 : e0 x = e0 y)
    (hit : ∀ k, ∃ m, stageEnd run e0 Stop k x ≤ m ∧ Stop k m (run x m))
    (within : stageEnd run e0 Stop n x ≤ T)
    (agree : ∀ m ≤ T, run x m = run y m) :
    ∀ k ≤ n, stageEnd run e0 Stop k x = stageEnd run e0 Stop k y := by
  intro k
  induction k with
  | zero => intro _; exact same0
  | succ k ih =>
    intro hk
    have same := ih (by omega)
    have earlier := (stageEnd_mono run e0 Stop x hk).trans within
    rw [stageEnd_succ, stageEnd_succ, ← same]
    exact firstAfter_agree_of_run (hit k) earlier agree

end Chain

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3)

/-- The shared prefix has a candidate endpoint supplied by the installed row proofs. -/
theorem shared_prefix_hit {g : D → BitVec 256}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j) :
    ∃ t, cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i (m, g) ≤ t ∧
      hitAt sk (keyedView tree0 top) (keyedView mark0 top) s i j.val (m, g) t := by
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let x : Sample D := (m, g)
  let n := cutTime sub sk (readyOf sub sk tree mark) i x
  obtain ⟨_, op, rd⟩ := trace_cut_ready sub sk (readyOf sub sk tree mark) i x j live
  have parts := SignerLog.Scan.Offers.lower_supply (entryOf sub sk x) (tree x) (hashOf x) (mark x)
  have seg := prefix_segment (sk, m) rfl (parts i j.val) s rd
  obtain ⟨k, _, hit⟩ := FixedSegment.reach_after (image := sub.image .sign) (h := hashOf x)
    (z := entryOf sub sk x) (n := n) op seg
  exact ⟨n + k, Nat.le_add_right _ _, hit⟩

/-- Equal fixed-time observations and named replies determine the cut's transcript class. -/
theorem shared_kap_eq_of_reveals {T : ℕ} {g g' : D → BitVec 256}
    (within : cutT sk top m tree0 mark0 i g ≤ T)
    (obs : obsAt sub sk m T g = obsAt sub sk m T g')
    (key : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D))
    (seed : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m)))) :
    kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g' := by
  have cuts := cutsG_agree sk top m tree0 mark0 within obs key seed i le_rfl
  have time : cutT sk top m tree0 mark0 i g = cutT sk top m tree0 mark0 i g' := by
    unfold cutT Cuts.timeL
    rw [cuts]
  unfold kap
  refine Prod.ext (Fin.ext time) (Prod.ext ?_ (Prod.ext key seed))
  rw [← time]
  exact obsAt_mono sub sk m within obs

/-- Agreement through the end of the shared prefix pins its first endpoint. -/
theorem shared_prefix_agree {T : ℕ} {g g' : D → BitVec 256}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j)
    (classes : kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g')
    (within : e0C sk top m i tree0 mark0 s g ≤ T)
    (obs : obsAt sub sk m T g = obsAt sub sk m T g')
    (ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g') :
    e0C sk top m i tree0 mark0 s g = e0C sk top m i tree0 mark0 s g' := by
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let ready := readyOf sub sk tree mark
  let x : Sample D := (m, g)
  let y : Sample D := (m, g')
  have time : cutTime sub sk ready i x = cutTime sub sk ready i y := cutTime_class classes
  have live' : liveAt sub sk tree mark i y = some j := (liveAt_class classes).symm.trans live
  have hk := kap_key classes
  have hs := kap_seed classes
  have hi : @Eq (BitVec 256) (hashOf x (SaltWire.index (zM sk m) (hashOf x) i))
      (hashOf y (SaltWire.index (zM sk m) (hashOf y) i)) :=
    congrArg (fun c => c.2.2.1) ctx
  have stops (v : MachineState) :
      Stop (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val s v ↔
      Stop (entryOf sub sk y) (tree y) (hashOf y) (mark y) i j.val s v := by
    change Stop (zM sk m) (tree0 m (keyView top x)) (hashOf x)
        (mark0 m (keyView top x)) i j.val s v ↔
      Stop (zM sk m) (tree0 m (keyView top y)) (hashOf y)
        (mark0 m (keyView top y)) i j.val s v
    rw [hk]
    exact stop_congr hs hi s
  have hit := shared_prefix_hit sk top m i tree0 mark0 j s live
  have early : Nat.find hit ≤ T := by
    unfold e0C prefTime at within
    rw [live] at within
    simp only [dif_pos hit] at within
    exact within
  have candidates (t : ℕ) (ht : t ≤ T) :
      (cutTime sub sk ready i x ≤ t ∧ hitAt sk tree mark s i j.val x t) ↔
      (cutTime sub sk ready i y ≤ t ∧ hitAt sk tree mark s i j.val y t) := by
    have run := runAt_det sub sk m obs ht
    have op : runOpen sub sk x t ↔ runOpen sub sk y t := by unfold runOpen; rw [run]
    have state : runState sub sk x t = runState sub sk y t := congrArg Execution.state run
    refine and_congr (by rw [time]) ?_
    unfold hitAt
    rw [state]
    exact or_congr (and_congr op (stops _)) (not_congr op)
  obtain ⟨hy, first⟩ := Cuts.find_agree hit early candidates
  unfold e0C prefTime
  rw [live, live']
  simp only [dif_pos hit, dif_pos hy, first _]

/-- Compare the reached pass predicates and the observations used by the stage laws. -/
theorem shared_stage_observation_agree {n : ℕ} {g g' : D → BitVec 256}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j)
    (classes : kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g')
    (ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g') :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let observe := Chain.stageObs run (obsC sk top m i r0) e0 stop
    obsAt sub sk m (e n g) g = obsAt sub sk m (e n g) g' →
    observe n g = observe n g' ∧
      ∀ k, k < n →
        (PassC sk m i tree0 mark0 j Next k (e (k + 1) g) (run g (e (k + 1) g)) ↔
          PassC sk m i tree0 mark0 j Next k (e (k + 1) g') (run g' (e (k + 1) g'))) := by
  intro run e0 Next stop e observe obs
  have start : e0 g ≤ e n g := Chain.stageEnd_mono run e0 stop g (Nat.zero_le n)
  have e0eq := shared_prefix_agree sk top m i r0 tree0 mark0 j s live classes start obs ctx
  have runEq (t : ℕ) (ht : t ≤ e n g) : run g t = run g' t :=
    Prod.ext (runAt_det sub sk m obs ht) ctx
  have hit (k : ℕ) : ∃ t, e k g ≤ t ∧ stop k t (run g t) := by
    refine ⟨max CYCLE_LIMIT (e k g), le_max_right _ _, Or.inl ?_⟩
    exact fun op => (Nat.not_lt_of_ge (le_max_left _ _)) op.1
  have times := Chain.stageEnd_agree_of_run e0eq hit le_rfl runEq
  refine ⟨?_, ?_⟩
  · unfold observe Chain.stageObs
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases hk : k ≤ n
      · simp only [if_pos hk, times k hk]
      · simp only [if_neg hk]
    · rw [← times n le_rfl]
      exact Prod.ext obs ctx
  · intro k hk
    have le : k + 1 ≤ n := by omega
    rw [← times (k + 1) le, runEq _ (Chain.stageEnd_mono run e0 stop g le)]

/-- The observed coordinates that determine the shared stage start. -/
def sharedStageCoords (T : ℕ) (g : D → BitVec 256) : Finset D :=
  univ.filter fun q =>
    (q : Query) ∈ keyRead top ((m, g) : Sample D) ∨
    (q : Query) ∈ readBefore sub sk m T g ∨
    (q : Query) = SaltWire.seed (zM sk m) ∨
    (q : Query) = scanQuery sub sk i ((m, g) : Sample D)

private theorem shared_hash_agree {T : ℕ} {g g' : D → BitVec 256}
    (locked : Cyl (sharedStageCoords sk top m i T g) (fun q => g q.val) g')
    {q : Query} (used : q ∈ keyRead top ((m, g) : Sample D) ∨
      q ∈ readBefore sub sk m T g ∨ q = SaltWire.seed (zM sk m) ∨ q = scanQuery sub sk i (m, g)) :
    @Eq (BitVec 256) (hashOf ((m, g') : Sample D) q) (hashOf ((m, g) : Sample D) q) := by
  by_cases present : q ∈ D
  · let qD : D := ⟨q, present⟩
    have mem : qD ∈ sharedStageCoords sk top m i T g := mem_filter.mpr ⟨mem_univ _, used⟩
    change hashOf ((m, g') : Sample D) (qD : Query) = hashOf ((m, g) : Sample D) (qD : Query)
    simpa only [hashOf_mem] using locked ⟨qD, mem⟩
  · rw [hashOf_out present, hashOf_out present]

theorem shared_views_of_cylinder {T : ℕ} {g g' : D → BitVec 256}
    (locked : Cyl (sharedStageCoords sk top m i T g) (fun q => g q.val) g') :
    keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D) ∧
    obsAt sub sk m T g = obsAt sub sk m T g' ∧
    @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m))) ∧
    scanReply sub sk i ((m, g) : Sample D) = scanReply sub sk i ((m, g') : Sample D) := by
  let x : Sample D := (m, g)
  let y : Sample D := (m, g')
  have agree := shared_hash_agree sk top m i locked
  have seed := (agree (Or.inr (Or.inr (Or.inl rfl)))).symm
  have index : scanQuery sub sk i x = scanQuery sub sk i y := index_congr seed i
  have reply : scanReply sub sk i x = scanReply sub sk i y := by
    unfold scanReply
    rw [← index]
    exact (agree (Or.inr (Or.inr (Or.inr rfl)))).symm
  have keys : keyRead top y = keyRead top x :=
    calls_on_calls (hashOf x) (hashOf y) top fun _ hq => agree (Or.inl hq)
  have reads : readBefore sub sk m T g' = readBefore sub sk m T g :=
    calls_on_calls (hashOf x) (hashOf y) _ fun _ hq => agree (Or.inr (Or.inl hq))
  refine ⟨?_, ?_, seed, reply⟩
  · funext q
    unfold keyView
    change (if (q : Query) ∈ keyRead top x then some (g q) else none) =
      if (q : Query) ∈ keyRead top y then some (g' q) else none
    rw [keys]
    by_cases hq : (q : Query) ∈ keyRead top x
    · rw [if_pos hq, if_pos hq]
      exact congrArg some (by simpa only [hashOf_mem] using (agree (Or.inl hq)).symm)
    · rw [if_neg hq, if_neg hq]
  · funext q
    change (if (q : Query) ∈ readBefore sub sk m T g then some (g q) else none) =
      if (q : Query) ∈ readBefore sub sk m T g' then some (g' q) else none
    rw [reads]
    by_cases hq : (q : Query) ∈ readBefore sub sk m T g
    · rw [if_pos hq, if_pos hq]
      exact congrArg some (by simpa only [hashOf_mem] using (agree (Or.inr (Or.inl hq))).symm)
    · rw [if_neg hq, if_neg hq]

#print axioms shared_stage_observation_agree
#print axioms shared_views_of_cylinder

private theorem shared_cylinder_of_views {T : ℕ} {g g' : D → BitVec 256}
    (key : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D))
    (obs : obsAt sub sk m T g = obsAt sub sk m T g')
    (seed : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m))))
    (reply : scanReply sub sk i ((m, g) : Sample D) = scanReply sub sk i ((m, g') : Sample D)) :
    Cyl (sharedStageCoords sk top m i T g) (fun q => g q.val) g' := by
  intro q
  have used := (mem_filter.mp q.property).2
  rcases used with keyCall | signCall | seedCall | scanCall
  · have eq := congrFun key q.val
    unfold keyView at eq
    rw [if_pos keyCall] at eq
    split at eq
    · exact (Option.some.inj eq).symm
    · cases eq
  · have same := obsAt_agree sub sk m obs (q.val : Query) signCall
    simpa only [hashOf_mem] using same
  · have same : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (q.val : Query))
        (hashOf ((m, g') : Sample D) (q.val : Query)) := by
      rw [seedCall]
      exact seed
    simpa only [hashOf_mem] using same.symm
  · have idx : scanQuery sub sk i ((m, g) : Sample D) = scanQuery sub sk i ((m, g') : Sample D) :=
      index_congr seed i
    have same : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (q.val : Query))
        (hashOf ((m, g') : Sample D) (q.val : Query)) := by
      rw [scanCall]
      simpa only [scanReply, ← idx] using reply
    simpa only [hashOf_mem] using same.symm

private def sharedEntry (c : K D) (g : D → BitVec 256) : Prop :=
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  kap sk top m tree0 mark0 i g = c ∧
    liveAt sub sk tree mark i (m, g) = some j ∧
    kindAt sub sk tree mark i (m, g) = .shared ∧ stratAt sub sk tree mark i (m, g) = s

/-- A witnessed observation class restricted to the reached shared stage is a coordinate cylinder. -/
theorem shared_stage_cylinder (c : K D) (n : ℕ) {g g' : D → BitVec 256}
    (entry : sharedEntry sk top m i tree0 mark0 j s c g) :
    let r0 := sharedEntry sk top m i tree0 mark0 j s c
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let observe := Chain.stageObs run (obsC sk top m i r0) e0 stop
    let pass := fun k h => PassC sk m i tree0 mark0 j Next k (e (k + 1) h) (run h (e (k + 1) h))
    (∀ k < n, pass k g) →
    (r0 g' ∧ (∀ k < n, pass k g') ∧ observe n g = observe n g') ↔
      Cyl (sharedStageCoords sk top m i (e n g) g) (fun q => g q.val) g' := by
  intro r0 run e0 Next stop e observe pass passes
  let T := e n g
  constructor
  · rintro ⟨_, _, same⟩
    have time := Chain.stageObs_times same (k := n) le_rfl
    have obs := congrArg Prod.snd same
    change obsC sk top m i r0 (e n g) g = obsC sk top m i r0 (e n g') g' at obs
    rw [← time] at obs
    have points := congrArg Prod.snd obs
    exact shared_cylinder_of_views sk top m i
      (congrArg Prod.fst points) (congrArg Prod.fst obs)
      (congrArg (fun p => p.2.1) points) (congrArg (fun p => p.2.2.1) points)
  · intro locked
    obtain ⟨key, obs, seed, reply⟩ := shared_views_of_cylinder sk top m i locked
    have live := entry.2.1
    have cut : cutT sk top m tree0 mark0 i g =
        cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i (m, g) := by
      unfold cutT Cuts.timeL cutTime Cuts.time
      rw [cutAt_of_live sk (keyedView tree0 top) (keyedView mark0 top) live]
      rfl
    have within : cutT sk top m tree0 mark0 i g ≤ T := by
      rw [cut]
      exact (le_e0C sk top m i tree0 mark0 j s live).trans
        (Chain.stageEnd_mono run e0 stop g (Nat.zero_le n))
    have classes := shared_kap_eq_of_reveals sk top m i tree0 mark0 within obs key seed
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    have markEq : mark (m, g) = mark (m, g') := congrArg (mark0 m) key
    have kind : physKind sub sk tree mark i (m, g) = physKind sub sk tree mark i (m, g') := by
      unfold physKind
      rw [markEq, fsAt_class classes, reply]
    have entry' : r0 g' :=
      ⟨classes.symm.trans entry.1, (liveAt_class classes).symm.trans live,
        by unfold kindAt; rw [← kind]; exact entry.2.2.1,
        by unfold stratAt; rw [← kind]; exact entry.2.2.2⟩
    have ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g' :=
      Prod.ext key (Prod.ext seed (Prod.ext reply (propext ⟨fun _ => entry', fun _ => entry⟩)))
    obtain ⟨same, passEq⟩ :=
      shared_stage_observation_agree sk top m i r0 tree0 mark0 j s live classes ctx obs
    exact ⟨entry', fun k hk => (passEq k hk).mp (passes k hk), same⟩

#print axioms shared_stage_cylinder

#print axioms Chain.firstAfter_agree_of_run
#print axioms Chain.stageEnd_agree_of_run
#print axioms shared_kap_eq_of_reveals
#print axioms shared_prefix_hit
#print axioms shared_prefix_agree

end
end Alias29.U2752.LogCap.Price
