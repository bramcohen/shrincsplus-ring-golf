import SignLogA5InnerHeaders2752
import SignLogOwnerDispatchTree2752
import SignLogRingCopy2752
import SignOwnerOfferCode
import WordMem

/-! The count slot is outside Ready.frame. Replay the private selector
and installer computations of SignLogOwnerDispatchTree2752 and
SignLogOwnerTreeStart2752 with this extra projection.
See SignLogA5OwnerCounters2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Counters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {p : Word} {i : Nat} {h : Height}

private theorem rows_run {rs : List Row} (code : CodeAt SignerLog.image p (rowsCode rs i))
    (valid : rowsValid rs i) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) :
    ∃ t, Steps SignerLog.image s (rowsCost rs i) (rowsCost rs i) t ∧
      t.pc = p + offset (rowsCode rs i).length ∧ Fixed s t ∧ RowsTrace rs i s t := by
  induction rs generalizing s p i with
  | nil => exact ⟨_,.refl s,pc.trans (BitVec.add_zero p).symm,.refl _,.nil _ _⟩
  | cons r rs ih =>
    rw [rowsCode] at code
    rw [rowsValid] at valid
    obtain ⟨a,b⟩ := splitCodeOn code
    obtain ⟨u,q,e,d,f,v,setup,trace⟩ := Row.run_trace_on a valid.2.1 pc c pos valid.1
    obtain ⟨v',w,g,k,rest⟩ := ih b valid.2.2 e d (by omega)
    refine ⟨v',q.trans w,?_,f.trans k,.cons setup trace rest⟩
    rw [g,rowsCode,List.length_append,offset_add,BitVec.add_assoc]


private def beginRows : Result := (symRun {} prologue 0x1000 19).get (by decide +kernel)

private theorem begin_ok : symRun {} prologue 0x1000 19 = some beginRows := (Option.some_get _).symm

private theorem countAtEntry (pc : s.pc = h.entry) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧
      OwnerOffer.count t = 1150000 ∧ JoinHeaders.Installed h t := by
  obtain ⟨start,tail⟩ := splitCodeOn (image_at h)
  obtain ⟨bodyCode,_⟩ := splitCodeOn tail
  let v := beginRows.st.toState s (beginRows.pc.eval s + (h.entry - 0x1000#64))
  have r : Steps SignerLog.image s 19 19 v :=
    symRun_reloc begin_ok (by decide) start s pc True.intro
  have vpc : v.pc = h.entry + offset prologue.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,trace⟩ := rows_run bodyCode (valid h) vpc ⟨rfl,rfl⟩ (by decide)
  obtain ⟨inv,_,regs⟩ := inventory (h := h) trace rfl rfl rfl
  have last : w.pc = front h := e.trans (by cases h <;> rfl)
  obtain ⟨t,u,k,b,packet,cleared,next,_⟩ := finish_run last g.ctrl g.root inv
  have keep (x : Word) (hx : Beyond x) : t.getMem x = w.getMem x := by
    have count := Heap.width h
    have size : 1 < h.count := by cases h <;> decide
    apply cleared.other
    intro j hj
    have l := (inv.cells 2 (by decide) (by omega)).slot_range j hj
    have r := (inv.cells 3 (by decide) (by omega)).slot_range j hj
    unfold Beyond at hx
    constructor <;> intro eq <;> rw [eq] at hx <;> omega
  rw [unchanged_cost] at q
  have eq : 19 + rowsCost h.rows 1 + 396 = h.cost + 390 := by unfold Height.cost; omega
  refine ⟨t,((r.trans q).trans u).of_eq eq eq,?_,
    JoinHeaders.installed trace rfl rfl (fun x hx => keep x (.inl (by omega)))⟩
  change extractWord32 (t.getMem 0x100010) 0 = _
  rw [keep _ (by unfold Beyond; decide),g.mem _ (by decide)]
  exact WordMem.getWord32_setWord32_same s 0x100010 1150000

private theorem select_at : CodeAt SignerLog.image 0x7164 (select4 ++ select5 ++ select6) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem call_at (h : Height) : CodeAt SignerLog.image h.call [h.jal] := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl



private theorem call_tree (pc : s.pc = h.call) :
    ∃ t, Steps SignerLog.image s 1 1 t ∧ t.pc = h.entry ∧ t.getReg .x1 = h.link ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x11 = s.getReg .x11 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have op := CodeAt.fetch_at (call_at h) 0 h.jal rfl s (pc.trans (BitVec.add_zero _).symm)
  cases h
  · have q := Steps.of_jal_ra (off := 0x334) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · have q := Steps.of_jal_ra (off := 0x9e4) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · have q := Steps.of_jal_ra (off := 0x1110) (op.trans rfl)
    rw [pc] at q
    exact ⟨_,q,rfl,rfl,rfl,rfl,fun _ => rfl⟩

private theorem first (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧
      t.pc = (if s.getMem 4376 = 4 then 0x718c else 0x7178) ∧
      t.getReg .x8 = s.getMem 4376 ∧ t.getReg .x11 = s.getMem 4320 ∧
      t.getReg .x2 = 0x18d0 ∧ t.getMem 0x18f8 = 0 ∧
      ∀ a, a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  have code : CodeAt SignerLog.image 0x7164 select4 := CodeAt.sub select_at 0 5 (by decide)
  refine ⟨_,symRun_sound four code s pc ?_,?_,?_,?_,base,?_,?_⟩
  · simp only [Result.obligs, four.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · simp only [Result.toState_pc, four.res, E.eval, BinOp.eval, CmpOp.eval, base, beq_iff_eq]
    rfl
  · simp only [Result.toState_getReg, four.res, RegFile.get, E.eval, BinOp.eval, base]
    rfl
  · simp only [Result.toState_getReg, four.res, RegFile.get, E.eval, BinOp.eval, base]
    rfl
  · simp only [Result.toState_getMem, four.res, memEval, Addr.eval, E.eval, base]
    rfl
  · intro a ne
    apply Result.toState_getMem_frame
    simp only [four.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl
    simp only [Addr.eval, E.eval, base]
    exact ne

private theorem second (pc : s.pc = 0x7178) :
    Steps SignerLog.image s 2 2 (five.res.toState s) ∧
      (five.res.toState s).pc = (if s.getReg .x8 = 5 then 0x7244 else 0x7180) := by
  have code : CodeAt SignerLog.image 0x7178 select5 := CodeAt.sub select_at 5 2 (by decide)
  refine ⟨symRun_sound five code s pc True.intro,?_⟩
  simp only [Result.toState_pc, five.res, E.eval, CmpOp.eval, beq_iff_eq]
  rfl

private theorem third (pc : s.pc = 0x7180) :
    Steps SignerLog.image s 2 2 (six.res.toState s) ∧
      (six.res.toState s).pc = (if s.getReg .x8 = 6 then 0x72fc else 0x7188) := by
  have code : CodeAt SignerLog.image 0x7180 select6 := CodeAt.sub select_at 7 2 (by decide)
  refine ⟨symRun_sound six code s pc True.intro,?_⟩
  simp only [Result.toState_pc, six.res, E.eval, CmpOp.eval, beq_iff_eq]
  rfl

private theorem select_tree (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps SignerLog.image s h.selectCost h.selectCost t ∧ t.pc = h.call ∧
      t.getReg .x11 = s.getMem 4320 ∧ t.getReg .x2 = 0x18d0 ∧ t.getMem 0x18f8 = 0 ∧
      ∀ a, a ≠ 0x18f8 → t.getMem a = s.getMem a := by
  obtain ⟨u,r,p,x,y,b,z,m⟩ := first pc base
  rw [height] at p x
  cases h
  · exact ⟨u,r,p.trans rfl,y,b,z,m⟩
  · obtain ⟨q,e⟩ := second (s := u) (p.trans rfl)
    rw [x] at e
    exact ⟨_,r.trans q,e.trans rfl,y,b,z,m⟩
  · obtain ⟨q,e⟩ := second (s := u) (p.trans rfl)
    rw [x] at e
    obtain ⟨v,g⟩ := third (s := five.res.toState u) (e.trans rfl)
    have eq : (five.res.toState u).getReg .x8 = 6 := x
    rw [eq] at g
    exact ⟨_,(r.trans q).trans v,g.trans rfl,y,b,z,m⟩


private theorem logged_end {u : MachineState} {k c d : Nat} (r : Steps SignerLog.image s k c t) (q : Steps SignerLog.image s k d u) :
    t = u := by
  induction r generalizing d with
  | refl => cases q; rfl
  | step op step _ ih =>
    cases q with
    | step op' step' tail =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (step.symm.trans step')
      exact ih tail

#print axioms logged_end

theorem dispatchFacts (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value)
    (run : Steps SignerLog.image s (h.total+390) (h.total+390) t) :
    OwnerOffer.count t = 1150000 ∧ JoinHeaders.Installed h t := by
  obtain ⟨u,r,p,_⟩ := select_tree pc base height
  obtain ⟨v,q,e,_⟩ := call_tree p
  obtain ⟨z,k,count⟩ := countAtEntry e
  have eq : h.selectCost + 1 + (h.cost + 390) = h.total + 390 := (Nat.add_assoc _ _ _).symm
  rw [logged_end run (((r.trans q).trans k).of_eq eq eq)]
  exact count

theorem dispatchCount (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value)
    (run : Steps SignerLog.image s (h.total+390) (h.total+390) t) :
    OwnerOffer.count t = 1150000 :=
  (dispatchFacts pc base height run).1

theorem dispatchPad (out : Dispatched h s t) : t.getMem 0x18f8 = 0 := by
  obtain ⟨u,ready,_,_,_,pad,_⟩ := out.tree
  exact (ready.frame _ (by unfold OutsideTree; decide) (by unfold Beyond; decide)).trans pad

#print axioms dispatchFacts
#print axioms dispatchCount
#print axioms dispatchPad
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Counters
