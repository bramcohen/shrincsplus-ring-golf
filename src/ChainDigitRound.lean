import ChainDigitSteps

/-! One nonempty iteration. The exact query and both ordinary traces
are shared by the cost path and the simulation against `ideal`. -/

namespace Alias29.U2752.ChainDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}

def ready (s : MachineState) (base : Word) :=
  pre.res.st.toState (s.setPC (base + 72#64)) (base + 92#64)

theorem ready_mem (hs : Inv o base p st n x s) (w : Word) :
    (ready s base).getMem w =
      if w = 4120#64 then s.getReg .x7
      else if w = 4112#64 then s.getReg .x6
      else if w = 4096#64 then s.getReg .x13 ||| (s.getReg .x31 <<< (40 : Nat))
      else s.getMem w := by
  simp only [ready, SymState.toState_getMem, pre.res, memEval, Addr.eval, E.eval,
    MachineState.getReg_setPC, MachineState.getMem_setPC, hs.src]
  rfl

theorem ready_state (hs : Inv o base p st n x s) :
    Stable o p st n (ready s base) := by
  refine ⟨⟨?_, ?_⟩, hs.mode, hs.src, hs.len, hs.dst, hs.hdr, hs.count, hs.radix,
    hs.delta, ?_, ?_, ?_, ?_, ?_⟩
  · have regs := SymState.regsPreserved (clob := clobber) (st := pre.res.st) rfl
      (s.setPC (base + 72#64)) (base + 92#64)
    intro r hr
    exact (regs r hr).trans (hs.regs r hr)
  · intro w hw
    rw [ready_mem hs]
    have ne (v : Word) (lo : 4096 ≤ v.toNat) (hi : v.toNat < 4192) : w ≠ v := by
      rintro rfl
      omega
    rw [if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide)),
      if_neg (ne _ (by decide) (by decide)), hs.mem w hw]
  all_goals rw [ready_mem hs]
  exacts [hs.tree, hs.pad4, hs.pad5, hs.pad6, hs.pad7]

namespace Inline

theorem prepare (hc : CodeAt im base (code.take 39)) (hs : Inv o base p st (n+1) x s)
    (bound : st + (n+1) < 128) :
    Steps im s 6 6 (ready s base) ∧ fetch im (ready s base) = some (.base .ECALL) ∧
    hashArgumentsValid (ready s base) = true ∧ hashInput (ready s base) = p.query st x := by
  have jump : Steps im s 1 1 (s.setPC (base + 72#64)) := test hc hs (by omega)
  have sub : CodeAt im (base + 72#64) pack := CodeAt.sub hc 18 5 (by decide)
  let u := s.setPC (base + 72#64)
  have ok : pre.res.obligs u := by
    simp only [Result.obligs, pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u,
      MachineState.getReg_setPC, hs.src]
    decide
  have run := symRun_reloc pre rfl sub u rfl ok
  rw [show pre.res.pc.eval u = 4116#64 by rfl,
    bv_reloc_off base 72#64 4116#64 92#64 (by decide)] at run
  have hu := ready_state hs
  refine ⟨jump.trans run, (CodeAt.fetch_at hc 23 0x73#32 rfl _ rfl).trans decode_ecall,
    hashArgumentsValid_of _ 4096 4160 1 hu.src hu.len hu.dst le_rfl (by decide) (by decide)
      (by decide) (by decide), ?_⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ hu.src hu.len (by decide) (by decide)
  intro j hj
  have hdr : s.getReg .x13 ||| (s.getReg .x31 <<< (40 : Nat)) = p.words st x 0 := by
    rw [hs.hdr, hs.hi, header_word p (by omega)]
  rw [ready_mem hs]
  interval_cases j
  exacts [hdr, hs.tree, hs.lo, hs.mid, hs.pad4, hs.pad5, hs.pad6, hs.pad7]

private theorem written (hs : Stable o p st n s) (a : BitVec 256) :
    Stable o p st n (writeHash s a) := by
  have keep (w : Word) (hw : w.toNat < 4160 ∨ 4192 ≤ w.toNat) :
      (writeHash s a).getMem w = s.getMem w := by
    have far (v : Word) (lo : 4160 ≤ v.toNat) (hi : v.toNat < 4192) : w ≠ v := by
      rintro rfl
      omega
    rw [writeHash, MachineState.getMem_setPC, hs.dst]
    simp only [MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne]
    all_goals exact far _ (by decide) (by decide)
  refine ⟨⟨?_, ?_⟩, hs.mode, hs.src, hs.len, hs.dst, hs.hdr, hs.count, hs.radix,
    hs.delta, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords, hs.regs r hr]
  · intro w hw
    rw [keep w (by omega), hs.mem w hw]
  all_goals rw [keep _ (by decide)]
  exacts [hs.tree, hs.pad4, hs.pad5, hs.pad6, hs.pad7]

theorem reduce (hc : CodeAt im base (code.take 39)) (pc : s.pc = base + 92#64)
    (hs : Stable o p st (n+1) s) (hn : n+1 < 128) (a : BitVec 256) :
    ∃ t, Steps im (writeHash s a) 12 15 t ∧ Inv o base p (st+1) n (advance a) t := by
  let u := writeHash s a
  have hu := written hs a
  have answer :
      u.getMem (u.getReg .x12) = a.extractLsb' 0 64 ∧
      u.getMem (u.getReg .x12 + 8#64) = a.extractLsb' 64 64 ∧
      u.getMem (u.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    unfold u
    rw [hu.dst]
    unfold writeHash
    rw [hs.dst]
    exact ⟨rfl, rfl, rfl⟩
  have radix : u.getReg .x29 = 131#64 := hu.radix
  have sub : CodeAt im (base + 96#64) update := CodeAt.sub hc 24 11 (by decide)
  have upc : u.pc = base + 96#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ok : post.res.obligs u := by
    simp only [Result.obligs, post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u, hu.dst]
    decide
  have run := symRun_reloc post rfl sub _ upc ok
  rw [show post.res.pc.eval u = 4140#64 by rfl,
    bv_reloc_off base 96#64 4140#64 140#64 (by decide)] at run
  refine ⟨_, run.trans (back hc rfl), ⟨⟨⟨?_, hu.mem⟩, hu.mode, hu.src, hu.len, hu.dst, ?_,
    ?_, hu.radix, hu.delta, hu.tree, hu.pad4, hu.pad5, hu.pad6, hu.pad7⟩, rfl, ?_, ?_, ?_⟩⟩
  · have regs := SymState.regsPreserved (clob := clobber) (st := post.res.st) rfl u (base + 140#64)
    intro r hr
    exact (regs r hr).trans (hu.regs r hr)
  · change (writeHash s a).getReg .x13 + (writeHash s a).getReg .x30 = _
    rw [hu.hdr, hu.delta, header_step]
  · change (writeHash s a).getReg .x16 + 0xffffffffffffffff#64 = _
    rw [hu.count, bv_add_neg_one (by omega)]
  · exact answer.1.trans (limbs a).1.symm
  · let q := rv64_remu (u.getMem (u.getReg .x12 + 16#64)) (u.getReg .x29)
    change (((u.getMem (u.getReg .x12 + 8#64)) <<< (7 : Nat)) >>> (7 : Nat)) |||
      (q <<< (57 : Nat)) = _
    unfold q
    rw [radix, answer.2.1, answer.2.2]
    exact (limbs a).2.1.symm
  · change rv64_remu (u.getMem (u.getReg .x12 + 16#64)) (u.getReg .x29) >>> (7 : Nat) = _
    rw [radix, answer.2.2]
    exact (limbs a).2.2.symm

end Inline

theorem prepare (hc : CodeAt im base code) (hs : Inv o base p st (n+1) x s)
    (bound : st + (n+1) < 128) :
    Steps im s 6 6 (ready s base) ∧ fetch im (ready s base) = some (.base .ECALL) ∧
    hashArgumentsValid (ready s base) = true ∧ hashInput (ready s base) = p.query st x :=
  Inline.prepare (Inline.core hc) hs bound

theorem reduce (hc : CodeAt im base code) (pc : s.pc = base + 92#64)
    (hs : Stable o p st (n+1) s) (hn : n+1 < 128) (a : BitVec 256) :
    ∃ t, Steps im (writeHash s a) 12 15 t ∧ Inv o base p (st+1) n (advance a) t :=
  Inline.reduce (Inline.core hc) pc hs hn a

end Alias29.U2752.ChainDigit
