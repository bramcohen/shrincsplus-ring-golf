import SignLogOwnerTreeStart2752

/-! Dispatch the three supported heights to the capped installer.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem select_at : CodeAt SignerLog.image 0x7164 (select4 ++ select5 ++ select6) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem call_at (h : Height) : CodeAt SignerLog.image h.call [h.jal] := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t : MachineState} {h : Height}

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


structure Dispatched (h : Height) (s t : MachineState) : Prop where
  tree : ∃ u, Ready h u t ∧ u.getReg .x2 = 0x18d0 ∧ u.getReg .x1 = h.link ∧
    u.getReg .x11 = s.getMem 4320 ∧ u.getMem 0x18f8 = 0 ∧
    ∀ a, a ≠ 0x18f8 → u.getMem a = s.getMem a

theorem dispatch (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps SignerLog.image s (h.total+390) (h.total+390) t ∧ Dispatched h s t := by
  obtain ⟨u,r,p,pos,b,pad,m⟩ := select_tree pc base height
  obtain ⟨v,q,e,link,x,y,g⟩ := call_tree p
  obtain ⟨t,k,ready⟩ := install e
  have eq : h.selectCost + 1 + (h.cost + 390) = h.total + 390 := (Nat.add_assoc _ _ _).symm
  exact ⟨t,((r.trans q).trans k).of_eq eq eq,⟨⟨v,ready,x.trans b,link,y.trans pos,
    (g _).trans pad,fun a ne => (g a).trans (m a ne)⟩⟩⟩

theorem dispatchInstalled (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps SignerLog.image s (h.total+390) (h.total+390) t ∧ Dispatched h s t ∧
      ∃ v, v.pc = h.entry ∧ Steps SignerLog.image v (h.cost+390) (h.cost+390) t ∧
        Ready h v t ∧ v.getReg .x2 = 0x18d0 ∧ v.getReg .x11 = v.getMem 4320 := by
  obtain ⟨u,r,p,pos,b,pad,m⟩ := select_tree pc base height
  obtain ⟨v,q,e,link,x,y,g⟩ := call_tree p
  obtain ⟨t,k,ready⟩ := install e
  have eq : h.selectCost + 1 + (h.cost + 390) = h.total + 390 := (Nat.add_assoc _ _ _).symm
  exact ⟨t,((r.trans q).trans k).of_eq eq eq,⟨⟨v,ready,x.trans b,link,y.trans pos,
    (g _).trans pad,fun a ne => (g a).trans (m a ne)⟩⟩,
    v,e,k,ready,x.trans b,(y.trans pos).trans ((g 4320).trans (m 4320 (by decide))).symm⟩

#print axioms select_at
#print axioms call_at
#print axioms call_tree
#print axioms first
#print axioms second
#print axioms third
#print axioms select_tree
#print axioms dispatch
#print axioms dispatchInstalled
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
