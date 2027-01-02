import SignLogHT3HeapJoin2752
import SignLogCapMeterDown2752
import SignLogHT3HeapFirst2752
import SignLogCapMeterNext2752
import SignLogCapTopStatus2752

namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {E s t : MachineState} {im : Image} {b : Word} {T : Leaves}
  {A H : Heap} {j : Nat}

theorem State.tip_metered (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 412 ≤ j) (hi : j < 824) :
    SimRun im s (batchNode T j H) 645 (fun t G c => State b E T A (j-1) t G ∧ Meter.Charge (Meter.quota j) 1935 c) := by
  have pc := v.pc
  have mode := v.mode
  rw [if_neg (by omega)] at pc mode
  have run := tip_batch_counted code T lo hi H pc v.frame mode v.env (v.descent.tip lo)
  refine (run.inv (batchNode_completed T j H)).conseq le_rfl ?_
  rintro u G cost ⟨⟨done,fair,bl,complete,out⟩,changed⟩ le
  constructor
  case right =>
    unfold Meter.Charge Meter.quota
    rw [if_pos lo]
    have := fair.1
    omega
  have finished := done.finished lo hi complete out v.finished
  have pending := (done.preserved lo hi v.kept.saved v.pending).2.2
  have descent := done.descending lo hi v.descent changed
  obtain ⟨_,_,_,next,frame,flag,env,_,_,_,regs,mem⟩ := done
  refine ⟨next.trans (if_neg (by omega)).symm,frame,flag.trans (if_neg (by omega)).symm,
    v.kept.move (regs _ (by decide)) (regs _ (by decide)) ?_,env,pending,descent,finished,
    links_advance v.links changed (fun h => False.elim (by omega))⟩
  intro p g
  obtain ⟨writes,head,arr⟩ := protected_away g (by omega) hi
  rw [cap_tip lo] at writes arr
  apply mem _ _ (by omega) (by omega)
  rintro (buf|cursor|⟨low,up⟩)
  · exact writes (.inl buf)
  · exact writes (.inr (.inl cursor))
  · exact writes (.inr (.inr ⟨low,by omega⟩))

theorem State.join_metered (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 2 ≤ j) (hi : j < 412) :
    SimRun im s (batchNode T j H) (Meter.joinSteps2 j)
      (fun t G c => State b E T A (j-1) t G ∧ Meter.Charge (Meter.quota j) 1935 c) := by
  have run := Meter.join_batch2 code lo hi (v.pre lo hi)
  refine (run.inv (batch_indices T lo hi v.links v.descent v.finished)).conseq le_rfl ?_
  rintro u G cost ⟨⟨⟨out,bl⟩,ch⟩,ix⟩ _
  constructor
  case right =>
    unfold Meter.Charge Meter.quota
    rw [if_neg (by omega)]
    exact ⟨bl,le_trans (le_of_eq out.fair) (Nat.le_add_right _ _)⟩
  have eq : Same j s u := out.mem
  have hj : j < 824 := by omega
  refine ⟨?_,out.frame,?_,
    v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
      (fun p g => eq p (protected_out g lo hj)),out.env,eq.pending lo hj v.pending,
    v.descent.advance lo ch (fun _ _ lt _ own => eq _ (before_out hj lt own)),
    eq.publish hj v.finished out.fin ch,links_advance v.links ch (fun _ => ix)⟩
  · simp only [out.pc,TopBatch.combinePC,seek_pc,show j - 1 = 1 ↔ j = 2 by omega]
  · simp only [out.mode,show j - 1 = 1 ↔ j = 2 by omega]

theorem State.down_metered (code : HT3.Matched.Blocks im b) (n : ℕ) (hi : n ≤ 822)
    (v : State b E T A (n+1) s H) :
    SimRun im s (batchDown T n H) (Meter.budget n)
      (fun t G c => State b E T A 1 t G ∧ Meter.Charge (Meter.callsAt n) (1935*n) c) := by
  refine Meter.descend (R := State b E T A) ?_ n hi v
  intro j t G lo hj st
  unfold Meter.allowance
  split
  next h => exact st.tip_metered code h hj
  next h => exact st.join_metered code lo (by omega)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.TopSeek (loc)
variable {im : Image} {b : Word}

open SignerLog.HT3Walk (Lists Records)

theorem root_metered (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState} {x : Half}
    (init : HalfIndexed 1 rootShapes.1 rootShapes.2 x)
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s x) :
    SimRun im s (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
        (rootShapes.1.cap + rootShapes.2.cap) x >>= fun y => pure (decide1 y.2)) rootBound
      (fun t o c => (RootOut b T s t o ∧ Extra t o) ∧ Meter.ExactCost c ∧ c.blocks ≤ 59570) := by
  have k := root_kids
  have vl := Meter.visit_priced c T _ k.wl root_nodes.1
  have vr := Meter.visit_priced c T _ k.wr root_nodes.2
  rw [← fillP_succ T 1 rootShapes.1 rootShapes.2 _ x (by unfold room; omega)]
  have fr := Meter.fill_run c.scan k vl vr a (f := rootShapes.1.cap + rootShapes.2.cap)
    (by unfold room; omega)
  have runFill := fr.inv (fillP_indices 1 (nextP_indices T _) (nextP_indices T _) _ x init)
  refine (SimRun.bind runFill (P₂ := fun _ _ _ t o c =>
      (RootOut b T s t o ∧ Extra t o) ∧ Meter.ExactCost c ∧ c.blocks = 0)
    (m₂ := 6) ?_).conseq (rootV_tight x) ?_
  · rintro t ⟨yb, y⟩ c₁ ⟨⟨h, -⟩, ix, _⟩ _
    have keep (p : Word) : (t.setPC p).getMem = t.getMem := rfl
    cases yb
    · obtain ⟨tpc, -, qn⟩ := h.miss rfl
      have d : decide1 y = .retry y := by unfold decide1; dsimp only at qn; rw [qn]
      dsimp only
      rw [d]
      obtain ⟨w, run, wpc, w4, w7, keepW, memW⟩ :=
        TopBatch.full c.batch.batch (tpc.trans (full_pc b)) h.ctx.mode
      refine (SimRun.of_steps_val _ run).conseq (by omega) ?_
      rintro u o cost ⟨rfl, rfl, rfl⟩ -
      refine ⟨?_,Meter.straight run,rfl⟩
      refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_, w4, keepW, getMem_of_mem memW⟩,
        ix⟩
      rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl
    · obtain ⟨p, q', hq, tpc, t4, t17, t18, p1, p2, -⟩ := h.hit rfl
      dsimp only at hq p1 p2
      have off := root_offer c (tpc.trans (loc99 b).symm) (t4.trans h.ctx.root.symm)
      dsimp only
      by_cases tw : (y.l.twins || y.r.twins) = true
      · have d : decide1 y = .retry y := by unfold decide1; rw [hq]; simp only [tw, if_true]
        rw [d]
        set u := t.setPC (b + 0x5c0) with hu
        have x26 : u.getReg .x26 = 1 := by
          rw [hu, MachineState.getReg_setPC, h.twins, tw]; rfl
        have x7 : u.getReg .x7 = 0 := by rw [hu, MachineState.getReg_setPC]; exact h.ctx.mode
        have oc : TopCall.offerCost u = 2 := by unfold TopCall.offerCost; rw [if_pos x7]
        have op : TopCall.offerPC b u = b + 0x4b4 := by
          unfold TopCall.offerPC; rw [if_pos ⟨x7, by rw [x26]; decide⟩]
        have run2 := rc.offer (s := u) rfl
        rw [oc, op] at run2
        obtain ⟨w, run3, wpc, w4, w7, keepW, memW⟩ :=
          TopBatch.restart c.batch.batch (s := u.setPC (b + 0x4b4)) (batch_pc b)
        have run := (off.trans run2).trans run3
        refine (SimRun.of_steps_val _ run).conseq (by omega) ?_
        rintro v o cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_,Meter.straight run,rfl⟩
        refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_,
          by rw [w4, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun r hr => by rw [keepW r hr, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun p => by rw [getMem_of_mem memW p, MachineState.getMem_setPC, hu,
            MachineState.getMem_setPC]⟩, ix⟩
        rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl
      · have tf : (y.l.twins || y.r.twins) = false := Bool.eq_false_iff.mpr tw
        have d : decide1 y = .picked (pick rootShapes.1 y.l p.1) (pick rootShapes.2 y.r p.2) := by
          unfold decide1; rw [hq]; simp only [tf, Bool.false_eq_true, if_false]
        rw [d]
        refine (SimRun.of_steps_val _ off).conseq (by omega) ?_
        rintro w o cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_,Meter.straight off,rfl⟩
        obtain ⟨_, nX⟩ := rep_node rootShapes.1 y.l h.left
        obtain ⟨_, nY⟩ := rep_node rootShapes.2 y.r h.right
        rw [k.tl] at nX
        rw [k.tr] at nY
        have bX := nX.bound
        have bY := nY.bound
        have cX := cap_top rootShapes.1 k.wl
        have cY := cap_top rootShapes.2 k.wr
        rw [k.tl] at cX
        rw [k.tr] at cY
        have eX : y.l.at' p.1 = y.l.es[p.1].v := by
          unfold St.at'; rw [List.getD_eq_getElem _ _ p1]
        have eY : y.r.at' p.2 = y.r.es[p.2].v := by
          unfold St.at'; rw [List.getD_eq_getElem _ _ p2]
        have x26 : t.getReg .x26 = 0 := by rw [h.twins, tf]; rfl
        refine ⟨⟨ctx_pc _ h.ctx, regs_pc _ h.regs,
          fun p a b c => by rw [MachineState.getMem_setPC]; exact h.mem p a b c,
          rfl, fun ⟨_, h'⟩ => h' (by rw [MachineState.getReg_setPC]; exact x26), ?_, ?_, ?_⟩,
          ?_⟩
        · rw [MachineState.getReg_setPC, t17]; exact fits_slot (by decide) (by omega)
        · rw [MachineState.getReg_setPC, t18]; exact fits_slot (by decide) (by omega)
        · rw [TopCall.pair, node_pc, node_pc, node_slot t17 (nX.slots p.1 p1),
            node_slot t18 (nY.slots p.2 p2), pick_val, pick_val, eX, eY]
        · have st := store_initial (descending_start h.left h.right)
          have li := slot_in nX (by decide) (by omega) p1
          have ri := slot_in nY (by decide) (by omega) p2
          refine ⟨Lists.congr (s := t) rfl (store_lists st),
            Records.congr (s := t) rfl (store_records st (links_start ix)),?_,?_⟩
          · rw [MachineState.getReg_setPC,t17]
            exact li
          · rw [MachineState.getReg_setPC,t18]
            exact ri
  · rintro u o cost ⟨_,_,_,_,⟨⟨_,f1,hq,_⟩,_⟩,_,⟨post,f2,zero⟩,_,rfl⟩ _
    exact ⟨post,f1.add f2,by simp only [ExecCost.add,zero,Nat.add_zero]; exact hq.trans (rootQ_le x)⟩

private theorem empty_indexed : ∀ S : Shape, Indexed S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | .join _ l r => ⟨Nat.zero_le _, empty_indexed l, empty_indexed r,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem first_metered (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
      ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) :
    SimRun im s (firstPass T) rootBound (fun t o c => (RootOut b T s t o ∧ Extra t o) ∧ Meter.ExactCost c ∧ c.blocks ≤ 59570) :=
  root_metered c rc T (x := ⟨St.init rootShapes.1,St.init rootShapes.2,0,[]⟩)
    ⟨empty_indexed _,empty_indexed _,fun _ h => absurd h List.not_mem_nil⟩ a
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {E s : MachineState} {im : Image} {b : Word} {T : Leaves} {A H : Heap} {x : Half}

theorem root_metered_exit (v : State b E T A 1 s H)
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (pure (rootPick H)) 412807026
      (fun t o c => Status E t o ∧ Meter.Charge 0 0 c) := by
  obtain ⟨t,k,path,bound,offer⟩ := v.offer code.batch
  obtain ⟨u,n,last,le,done⟩ := offer.status rc
  refine (SimRun.of_steps_val _ (path.trans last)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨done,by simp [Meter.Charge]⟩

theorem recovery_metered (v : State b E T (retryHeap x) 823 s (retryHeap x))
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (recover T x) (Meter.budget 822 + 412807026)
      (fun t o c => Status E t o ∧ Meter.Charge 117080 (1935*822) c) := by
  have down := State.down_metered code 822 le_rfl v
  change SimRun im s (batchDown T 822 (retryHeap x) >>= fun G => pure (rootPick G)) _ _
  refine (SimRun.bind down (ideal₂ := fun G => pure (rootPick G)) (m₂ := 412807026)
    (P₂ := fun _ _ _ t o c => Status E t o ∧ Meter.Charge 0 0 c)
    (fun _ _ _ ready _ => root_metered_exit ready.1 code rc)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,⟨_,first⟩,_,⟨done,last⟩,_,rfl⟩ _
  exact ⟨done,by simpa only [Nat.add_zero,Meter.sum_blocks] using first.add last⟩

def meteredBudget := rootBound + (Meter.budget 822 + 412807026)

theorem walk_metered (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) meteredBudget
      (fun t o c => Status E t o ∧ Meter.Charge 176650 (1935*822) c) := by
  unfold fullPass
  have beginRun := first_metered code rc T start.seek
  refine (SimRun.bind beginRun (m₂ := Meter.budget 822 + 412807026)
    (P₂ := fun _ _ _ t o c => Status E t o ∧ Meter.Charge 117080 (1935*822) c)
    ?_).conseq le_rfl ?_
  · rintro t outcome _ ⟨⟨ro,extra⟩,_,_⟩ _
    rcases outcome with ⟨a,c⟩|x
    · obtain ⟨_,regs,mem,terminal⟩ := ro
      have offer : Offer b E t (some (a,c)) :=
        ⟨start.kept.fill regs mem,terminal,fun _ => extra⟩
      obtain ⟨u,k,path,bound,done⟩ := offer.status rc
      refine (SimRun.of_steps_val _ path).conseq
        (bound.trans (le_trans (by decide : 10 ≤ 412807026) (Nat.le_add_left _ _))) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact ⟨done,by simp [Meter.Charge]⟩
    · exact recovery_metered (retry_start start.kept start.last start.outs ro extra) code rc
  · rintro _ _ _ ⟨_,_,f,_,⟨_,eq,bl⟩,_,⟨done,last⟩,_,rfl⟩ _
    have first : Meter.Charge 59570 0 f := ⟨bl,le_of_eq eq⟩
    exact ⟨done,first.add last⟩

theorem walk_cycles {c : ExecCost} (run : Meter.Charge 176650 (1935*822) c)
    (steps : c.steps ≤ meteredBudget) : c.cycles + 1 ≤ 6660718945 := by
  unfold meteredBudget rootBound at steps
  rw [Meter.sum_steps] at steps
  obtain ⟨bl,cy⟩ := run
  omega
end

end Alias29.U2752.Top.Mem.SignerHeap
