import OwnerLoopTrace2752

/-! Recover the memory frame and exact pair loads at a recorded
owner comparison. A reuse can append in six or seven instructions.
Two consecutive PCs cannot both start a history suffix. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Live)
open TopBatch (Items w read small)
open TopBatch.Next (Action Frame)
open TopCombine (agrees cost slot ticks Skipped)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
  {p m n i j k fuel blocks cycles : Nat} {xs ys zs : Items} {q : Hash}

/-- For the same input and indices all lookup witnesses agree on
the first matching slot and the number of scan instructions. -/
private theorem lookup_cost (a : Action g s xs i j ys k) (active : j < g.n)
    (v : TopBatch.Next.Query g s u i j) :
    (Skipped u g.r → k = 11 + (cost u g.r + 1)) ∧
    ∀ l < g.r, Skipped u l → agrees u (slot u l) →
      k = 11 + (cost u l + 5 + 6) ∨ k = 11 + (cost u l + 5 + 7) := by
  have paired {z : MachineState} (witness : TopBatch.Next.Query g s z i j) (a : Nat) :
      (agrees z (slot z a) ↔ agrees u (slot u a)) ∧ cost z a = cost u a := by
    have same (x : Word) : TopCombine.read z x = TopCombine.read u x := by
      rw [TopCombine.read,TopCombine.read,MachineState.getWord32,MachineState.getWord32,
        MachineState.getMem,MachineState.getMem,witness.mem,v.mem]
    constructor
    · simp only [agrees,slot,witness.start,v.start,witness.left,v.left,witness.right,v.right,same]
    · induction a with
      | zero => rfl
      | succ a ih => simp only [cost,ih,ticks,slot,witness.start,v.start,witness.left,v.left,same]
  cases a with
  | last | reset => omega
  | skip _ ne => exact absurd v.equal ne
  | issue _ w miss =>
    refine ⟨fun _ => ?_,fun l lt _ hit => ?_⟩
    · rw [(paired w g.r).2]
    · exact ((miss l lt).2 ((paired w l).1.mpr hit)).elim
  | @reuse z t _ w lt old found =>
    refine ⟨fun miss => ((miss t lt).2 ((paired w t).1.mp found)).elim,?_⟩
    intro l _ prev hit
    have eq : t = l := by
      rcases Nat.lt_trichotomy t l with h|h|h
      · exact ((prev t h).2 ((paired w t).1.mp found)).elim
      · exact h
      · exact ((old l h).2 ((paired w l).1.mpr hit)).elim
    subst l
    rw [(paired w t).2]
    split <;> simp

private def Boundary (base : Word) (s : MachineState) :=
  s.pc = base+340 ∨ s.pc = base+508 ∨ s.pc = base+0

private theorem boundary (hist : History q b r g p m n fuel s xs t ys blocks cycles) :
    Boundary (loc b r) s := by
  cases hist with
  | turn pc => exact .inl (pc.trans (shift 85).symm)
  | finish pc => exact .inr (.inl (pc.trans (shift 127).symm))
  | insert pc => exact .inr (.inr (pc.trans (BitVec.add_zero _).symm))

private theorem separated {op : Instruction} (site : Site b r)
    (start : Boundary (loc b r) s) (f : fetch Signer.image s = some op)
    (step : ordinaryStep s op = some t) (next : Boundary (loc b r) t) : False := by
  rcases start with pc|pc|pc
  · have eq : fetch Signer.image s = some (.base (.LWU .x8 .x28 116)) :=
      (CodeAt.fetch_at (flow site) 6 0x074e6403 rfl s (by
        rw [pc]
        change loc b r+340 = loc b r+316+24
        rw [BitVec.add_assoc]; rfl)).trans rfl
    cases Option.some.inj (f.symm.trans eq)
    unfold ordinaryStep at step
    split at step <;> try contradiction
    rename_i hit
    cases hit
    split at step <;> cases step
    simp only [Boundary,execInstrBr,MachineState.setPC,pc,BitVec.add_assoc,
      BitVec.add_right_inj] at next
    exact absurd next (by decide)
  · have eq : fetch Signer.image s = some (.base (.BEQ .x4 .x6 288)) :=
      (CodeAt.fetch_at (OwnerBatch.tail_at site) 0 _ rfl s (by
        rw [pc,BitVec.add_zero]; exact shift 127)).trans rfl
    cases Option.some.inj (f.symm.trans eq)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true] at step
    split at step <;> cases step <;> simp only [Boundary,MachineState.setPC,pc,BitVec.add_assoc,
      BitVec.add_right_inj] at next <;> exact absurd next (by decide)
  · have eq := site.branch (pc.trans (BitVec.add_zero _))
    cases Option.some.inj (f.symm.trans eq)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true] at step
    split at step <;> cases step <;> simp only [Boundary,MachineState.setPC,pc,BitVec.add_assoc,
      BitVec.add_right_inj] at next <;> exact absurd next (by decide)

private theorem same_end {l a d : Nat} (site : Site b r)
    (x : Steps Signer.image s k a t) (y : Steps Signer.image s l d u)
    (lo : k ≤ l) (hi : l ≤ k+1) (ended : Boundary (loc b r) t) (z : Boundary (loc b r) u) :
    t = u := by
  induction x generalizing l d with
  | refl =>
    cases y with
    | refl => rfl
    | @step _ _ _ _ n _ f st tail =>
      have : n = 0 := by omega
      subst n
      cases tail
      exact (separated site ended f st z).elim
  | step f first _ ih =>
    cases y with
    | refl => omega
    | step h second tail =>
      cases Option.some.inj (f.symm.trans h)
      cases Option.some.inj (first.symm.trans second)
      exact ih tail (by omega) (by omega) ended

/-- A non-HASH turn may update the output table. If it reaches the
matched site then the registers name the row and column compared
before advancing the right cursor. -/
structure TurnReads (b : Word) (r : Nat) (g : HT3.Loop.Layout)
    (s t : MachineState) (i j : Nat) : Prop where
  frame : Frame g s t
  request : t.pc = loc b r → i < g.m ∧ j < g.n ∧
    t.getReg .x17 = w (read s (g.row i)) ∧ t.getReg .x18 = w (read s (g.col j))

theorem History.turn_reads (tail : History q b r g p m n fuel u ys t zs blocks cycles)
    (site : Site b r) (pc : s.pc = loc b (r+85)) (v : Live g p m n s xs i j)
    (run : Steps Signer.image s (k+guardCost g s j) (k+guardCost g s j) u)
    (act : Action g s xs i j ys k) : TurnReads b r g s u i j := by
  have identify {z : MachineState} {l d : Nat} (steps : Steps Signer.image s l d z)
      (bounds : k+guardCost g s j ≤ l+1 ∧ l ≤ k+guardCost g s j+1)
      (out : Boundary (loc b r) z) : u = z := by
    rcases le_total (k+guardCost g s j) l with le|le
    · exact same_end site run steps le bounds.2 (boundary tail) out
    · exact (same_end site steps run le bounds.1 out (boundary tail)).symm
  have ordinary {z : MachineState} {l d : Nat} (steps : Steps Signer.image s l d z)
      (bounds : k+guardCost g s j ≤ l+1 ∧ l ≤ k+guardCost g s j+1)
      (frame : Frame g s z) (out : z.pc = loc b r+340 ∨ z.pc = loc b r+508) :
      TurnReads b r g s u i j := by
    have eq := identify steps bounds (out.imp_right Or.inl)
    subst z
    refine ⟨frame,?_⟩
    intro req
    have same := req.trans (BitVec.add_zero _).symm
    rcases out with h|h <;> rw [h,BitVec.add_right_inj] at same <;> exact absurd same (by decide)
  have c := flow site
  have startPC := pc.trans at_compare.symm
  by_cases live : j < g.n
  · obtain ⟨z,cmp,next,_,mem,left,right,here⟩ :=
      TopBatch.Next.compare_one_shared c startPC v.cur live
    by_cases eq : TopCombine.label s .x29 = TopCombine.label s .x31
    · rw [if_neg (by rw [eq]; simp)] at here
      have extra : guardCost g s j = 1 := if_pos ⟨live,eq⟩
      have guard := OwnerBatch.nonroot site (here.trans (shift 93)) next.ready.ctl.ne
      obtain ⟨y,openOld,lookup,st,start,last⟩ := TopCombine.old_start_shared c
        (s := z.setPC (loc b (r+108))) (shift 108).symm next.ready.ctl.ne next.ready.ctl.frameSpan
      change y.getReg .x8 = TopCombine.read z (z.getReg .x4+0) at start
      change y.getReg .x9 = TopCombine.read z (z.getReg .x4+44) at last
      rw [next.ready.ctl.frame,show w g.f+0 = w g.f from BitVec.add_zero _,
        TopBatch.word_read,next.ready.data.start] at start
      rw [next.ready.ctl.frame,show w g.f+44 = w (g.f+44) from bv_ofNat_add _ _,
        TopBatch.word_read,next.ready.data.complete] at last
      have query : TopBatch.Next.Query g s y i j :=
        ⟨st.mem.trans mem,eq,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
      have costs := lookup_cost act live query
      have cur := next.advance (t := y) st.kept st.mem
      have slots := g.slots.2
      have bound := g.array.2
      have valid : TopCombine.span (y.getReg .x8) (32*g.r) := by
        rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
        exact ⟨g.slots.1,by omega⟩
      have lim : (y.getReg .x9).toNat = (y.getReg .x8).toNat + 32*g.r := by
        rw [last,start,small (by omega),small (by omega)]
      obtain ⟨w,l,scan,_,fixed,result⟩ :=
        TopCombine.oldPairs_shared c lookup g.r valid lim cur.writable
      have all := ((cmp.trans guard).trans openOld).trans scan
      rcases result with ⟨none,count,exit,same⟩ | ⟨a,lt,prev,ok,count,exit,save,_,_⟩
      · have := costs.1 none
        have dest : Boundary (loc b r) w := .inr (.inr exit)
        have endEq := identify all (by omega) dest
        subst w
        exact ⟨.same (same.trans query.mem),fun _ => ⟨v.cur.row,live,
          (fixed .x17 (by decide)).trans query.left,(fixed .x18 (by decide)).trans query.right⟩⟩
      · have := costs.2 a lt prev ok
        refine ordinary all ?_ ((Frame.same query.mem).trans (TopBatch.Next.saved_frame cur save)) ?_
        · split at count <;> omega
        · split at exit
          · exact .inl exit
          · exact .inr exit
    · rw [if_pos (bne_iff_ne.mpr eq)] at here
      have len : k = 8 := by
        cases act with
        | issue _ v _ | reuse _ v _ _ _ => exact absurd v.equal eq
        | _ => omega
      exact ordinary cmp (by simp [guardCost,eq,len]) (.same mem) (.inl here)
  · have last := Nat.le_antisymm v.cur.col (Nat.le_of_not_lt live)
    have extra : guardCost g s j = 0 := if_neg (fun x => live x.1)
    have len : k = 5 ∨ k = 6 := by cases act <;> omega
    obtain ⟨z,_,mem,exit⟩ := TopBatch.Next.end_row_shared c startPC v.cur last
    rcases exit with ⟨_,st,next,_⟩ | ⟨_,st,next,_⟩
    · exact ordinary st (by omega) (.same mem) (.inr next)
    · exact ordinary st (by omega) (.same mem) (.inl next)

#print axioms History.turn_reads

end Alias29.U2752.OwnerLoop
