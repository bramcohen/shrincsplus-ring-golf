import ReaderRoundRetry2752

/-! Retain the first-pass heap also on a direct hit. See ReaderRoundCells2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC silentSim restrictedTrace)
open SignerLog.HT3Walk (liveCall liveBlocks InList Records source_mem listStart listEnd)
open Signer.SaveTop (source ptr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

variable {im : Image} {b : Word}

def DirectHit (t : MachineState) (y : Half) : Outcome → Prop
  | .retry _ => True
  | .picked _ _ => ∃ p, y.q.head? = some p ∧ SlotPair t (retryHeap y) p

def firstSlots (T : Leaves) (x : Half) : OracleComp HashSpec (Half × Outcome) :=
  fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (rootShapes.1.cap + rootShapes.2.cap) x >>= fun y => pure (y.2,decide1 y.2)

theorem directSlots (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState} {x : Half}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s x) :
    SimRun im s (firstSlots T x) rootBound
      (fun t o _ => RootOut b T s t o.2 ∧ DirectHit t o.1 o.2) := by
  unfold firstSlots
  have k := root_kids
  have vl := visit_priced c T _ k.wl root_nodes.1
  have vr := visit_priced c T _ k.wr root_nodes.2
  rw [← fillP_succ T 1 rootShapes.1 rootShapes.2 _ x (by unfold room; omega)]
  have fr := fill_run c.scan k vl vr a (f := rootShapes.1.cap + rootShapes.2.cap)
    (by unfold room; omega)
  refine (SimRun.bind fr (P₂ := fun _ _ _ t (o : Half × Outcome) _ => RootOut b T s t o.2 ∧ DirectHit t o.1 o.2)
    (m₂ := 6) ?_).conseq (rootV_tight x) ?_
  · rintro t ⟨yb, y⟩ c₁ ⟨h, -⟩ _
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
      refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_, w4, keepW, getMem_of_mem memW⟩,
        True.intro⟩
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
        refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_,
          by rw [w4, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun r hr => by rw [keepW r hr, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun p => by rw [getMem_of_mem memW p, MachineState.getMem_setPC, hu,
            MachineState.getMem_setPC]⟩, True.intro⟩
        rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl
      · have tf : (y.l.twins || y.r.twins) = false := Bool.eq_false_iff.mpr tw
        have d : decide1 y = .picked (pick rootShapes.1 y.l p.1) (pick rootShapes.2 y.r p.2) := by
          unfold decide1; rw [hq]; simp only [tf, Bool.false_eq_true, if_false]
        rw [d]
        refine (SimRun.of_steps_val _ off).conseq (by omega) ?_
        rintro w o cost ⟨rfl, rfl, rfl⟩ -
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
        · exact ⟨p,by simp only [hq,List.head?_cons],⟨t17,t18,⟨t,rfl,HeapRows.first (x := y) h.left h.right⟩⟩⟩
  · rintro u o cost ⟨_, _, _, _, _, _, hh, _, _⟩ -
    exact hh

def emptyHalf : Half := ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩

private theorem retainIndex {α : Type} (p : OracleComp HashSpec α) (f : α → Half)
    (h : PathInv FirstIndices (p >>= fun y => pure (decide1 (f y)))) :
    PathInv (fun o : Half × Outcome => FirstIndices o.2)
      (p >>= fun y => pure (f y,decide1 (f y))) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact h
  | query_bind q k ih => exact fun v => ih v (h v)

theorem firstSlotsIndex (T : Leaves) :
    PathInv (fun o : Half × Outcome => FirstIndices o.2) (firstSlots T emptyHalf) := by
  unfold firstSlots
  exact retainIndex _ Prod.snd (firstPass_indices T)

#print axioms directSlots
#print axioms firstSlotsIndex
end Alias29.U2752.Top.Mem
