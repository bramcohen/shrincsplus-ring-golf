import TopHashEntry
import SignLogCapAppend2752

/-! The capped owner matched block, offsets 90 to 131 of an owner seek window: the pair
packet and HASH call (TopHash's words, reused), the reply reduction (TopHash's words), and
the capped entry store, which writes the same four doublewords as TopHash's store in a
different order and leaves the label in x16. The insert call at offset 132 is
SignLogCapAppend2752's. The TopHash lemmas need the whole HT3 code (PairBlock), whose
store differs from the capped one, so the call and reply proofs are copied over
PairFront, which names only the shared words. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire
open TopHash
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

structure PairFront (im : Image) (base : Word) : Prop where
  branch : ∀ s : MachineState, s.pc = base+136 →
    ∃ off, fetch im s = some (.base (.BEQ .x4 .x6 off))
  prepare : CodeAt im (base+140) ((TopHash.code.drop 35).take 12)
  hash : ∀ s : MachineState, s.pc = base+188 → fetch im s = some (.base .ECALL)
  tail : CodeAt im (base+192) ((TopHash.code.drop 48).take 1)
  reduce : CodeAt im (base+196) ((TopHash.code.drop 49).take 10)

variable {s t u : MachineState} {im : Image} {base : Word}

theorem PairFront.prep (h : PairReady s) (block : PairFront im base) (pc : s.pc = base+136) :
    Steps im s 13 13 (pairState s base) := by
  obtain ⟨off,branch⟩ := block.branch s pc
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 off)) = some (s.setPC (base+140)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, pc,
      BitVec.add_assoc, beq_false_of_ne h.nonroot, Bool.false_eq_true, if_false]
    rfl
  have run := symRun_reloc pair rfl block.prepare (s.setPC (base+140))
    rfl ((Oblig.all_setPC s _ _).mpr h.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [pair.res, E.eval]), SymState.toState_setPC_base] at run
  exact .step branch step run

private theorem prepFrame' (st : SymState) (s : MachineState) (pc : Word)
    (regs : regFilePreserved clobber st.regs = true)
    (mem : ∀ x ∈ st.mem, 0x2000 ≤ (x.1.eval s).toNat ∧ (x.1.eval s).toNat < 0x2040 ∧
      x.1.eval s ≠ 0x2008) : Frame s (st.toState s pc) := by
  refine ⟨SymState.regsPreserved regs s pc, ?_, memEval_frame _ _ _ (fun x hx => (mem x hx).2.2.symm)⟩
  intro p hp
  apply memEval_frame
  intro x hx eq
  rw [eq] at hp
  have := mem x hx
  omega

theorem PairFront.call (h : PairReady s) (block : PairFront im base) (pc : s.pc = base+136) :
    Call im s (pairState s base) 13 (pairWords s) := by
  have f : Frame s (pairState s base) := by
    apply prepFrame' _ _ _ rfl
    simp only [pair.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, h.src] <;> decide
  have ports := f.ports h.toPorts
  refine ⟨block.prep h pc, block.hash _ rfl,
    ports, ?_, f⟩
  apply hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ ports.src ports.bytes (by decide) (by decide)
  intro j hj
  simp only [pairState, SymState.toState_getMem, pair.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, h.src]
  interval_cases j <;> rfl

private theorem parse' {a : BitVec 256} (here : PairFront im base)
    (pc : t.pc = base+196) (ans : Answer t a) (shift : t.getReg .x19 = 56) (f : Frame s t) :
    Steps im t 10 13 (parsed t base) ∧
    Parsed s (parsed t base) a (t.getReg .x17) (t.getReg .x18) := by
  have valid : reduce.res.obligs t := by
    simp only [Result.obligs, reduce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ans.dst]
    decide
  have run := symRun_reloc reduce rfl here.reduce t pc valid
  rw [bv_reloc_off _ _ _ 236 (by simp [reduce.res, E.eval])] at run
  have result : Frame t (parsed t base) := ⟨SymState.regsPreserved rfl t _, fun _ _ => rfl, rfl⟩
  have w0 : t.getMem (t.getReg .x12) = a.extractLsb' 0 64 := by
    rw [ans.dst]
    exact ans.words 0 (by decide)
  have w1 : t.getMem (t.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [ans.dst]
    exact ans.words 1 (by decide)
  have w2 : t.getMem (t.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [ans.dst]
    exact ans.words 2 (by decide)
  have amount : (64#64 - t.getReg .x19).toNat % 64 = 8 := by rw [shift]; rfl
  have offset : (t.getReg .x19).toNat % 64 = 56 := by rw [shift]; rfl
  refine ⟨run, ⟨⟨result.ports ans.toPorts, ans.words⟩, f.trans result,
    w0, ?_, ?_, rfl, rfl, shift⟩⟩
  · simp only [parsed, SymState.toState_getReg, reduce.res, RegFile.get, E.eval, BinOp.eval,
      w1, amount]
    rfl
  · simp only [parsed, SymState.toState_getReg, reduce.res, RegFile.get, E.eval, BinOp.eval,
      ans.radix, w1, w2, amount, offset]
    rfl

private theorem tailFrame' (st : SymState) (t : MachineState) (b : Word)
    (regs : regFilePreserved clobber st.regs = true) (mem : st.mem = []) :
    Frame t (st.toState t b) :=
  ⟨SymState.regsPreserved regs t b, fun p _ => SymState.memEq_of_nil mem t b p,
    SymState.memEq_of_nil mem t b _⟩

theorem PairFront.reply (h : PairReady s) (block : PairFront im base) (pc : s.pc = base+136)
    (a : BitVec 256) :
    Steps im (writeHash (pairState s base) a) 11 14 (pairResult s base a) ∧
    (pairResult s base a).pc = base+236 ∧
    Parsed s (pairResult s base a) a (s.getReg .x17) (s.getReg .x18) := by
  let t := writeHash (pairState s base) a
  let u := pairTail.res.st.toState t (base+196)
  obtain ⟨ans, f⟩ := (block.call h pc).answer a
  have start : t.pc = base + 192 := by
    change base + 188 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have step := symRun_reloc pairTail rfl block.tail t start True.intro
  rw [bv_reloc_off _ _ _ 196 (by simp [pairTail.res, E.eval])] at step
  have g : Frame t u := tailFrame' _ _ _ rfl rfl
  have ready : Answer u a := ⟨g.ports ans.toPorts, ans.words⟩
  obtain ⟨run,result⟩ := parse' block rfl ready rfl (f.trans g)
  exact ⟨step.trans run, rfl, result⟩

def capStoreWords : List (BitVec 32) :=
  [0x00426403,0x00d43023,0x00f43423,0x01142823,0x01242a23,0x01426483,0x00c4e483,0xfff00813,
   0x02987833,0x00180813,0x02987833,0x02e80833,0x0296f9b3,0x01380833,0x02987833,0x01042c23,
   0x00042e23]

shrincs_block capStore := symRun {noAlias := true} capStoreWords 4096 17

private theorem separate' {p q : Word} (hp : Span p 64) (hq : Span q 32)
    (ord : p.toNat + 64 ≤ q.toNat) (i j : Word) (hi : i.toNat < 64) (hj : j.toNat < 32) :
    p + i ≠ q + j := by
  have hpEnd := hp.hi
  have hqEnd := hq.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  intro h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_add_of_lt (by omega), BitVec.toNat_add_of_lt (by omega)] at eq
  omega

theorem capValid (space : Space s) : capStore.res.obligs s := by
  simp only [Result.obligs, capStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, UnOp.eval,
    BinOp.eval, LoadKind.fromWord]
  have n := separate' space.nodeFrame space.dest space.nodeBefore
  have p := separate' space.parentFrame space.dest space.parentBefore
  have nv := space.nodeFrame.valid
  have pv := space.parentFrame.valid
  have dv := space.dest.valid
  refine ⟨dv 28 4 ?_ ?_ ?_, dv 24 4 ?_ ?_ ?_, p 8 0 ?_ ?_, p 8 8 ?_ ?_, p 8 16 ?_ ?_,
    space.parentFrame.align, pv 12 4 ?_ ?_ ?_, n 16 0 ?_ ?_, n 16 8 ?_ ?_, n 16 16 ?_ ?_,
    nv 20 4 ?_ ?_ ?_, dv 20 4 ?_ ?_ ?_, space.dest.align, dv 16 4 ?_ ?_ ?_, dv 8 8 ?_ ?_ ?_,
    dv 0 8 ?_ ?_ ?_, space.nodeFrame.align, nv 4 4 ?_ ?_ ?_⟩ <;> decide

def capStored (s : MachineState) (p : Word) := capStore.res.st.toState s (p+68)

theorem capSteps (space : Space s) {p : Word} (block : CodeAt im p capStoreWords)
    (pc : s.pc = p) : Steps im s 17 32 (capStored s p) := by
  have run := symRun_reloc capStore rfl block s pc (capValid space)
  have e : E.eval s capStore.res.pc + (p - 4096#64) = p + 68 := by
    simp only [capStore.res, E.eval]; bv_omega
  rw [e] at run
  exact run

private def halves' (w x y : Word) :=
  replaceWord32 (replaceWord32 w 0 (x.truncate 32)) 1 (y.truncate 32)

private theorem low_half' (w x y : Word) :
    extractWord32 (halves' w x y) 0 = x.truncate 32 := by
  rw [halves',(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]

private theorem cap_mem (p q : Word) :
    (capStored s p).getMem q =
      if q = TopHash.slot s + 24 then
        halves' (s.getMem (TopHash.slot s + 24))
          (residue (TopHash.modulus s) (s.getReg .x13) (s.getReg .x14)) 0
      else if q = TopHash.slot s + 16 then halves' (s.getMem (TopHash.slot s + 16)) (s.getReg .x17) (s.getReg .x18)
      else if q = TopHash.slot s + 8 then s.getReg .x15
      else if q = TopHash.slot s then s.getReg .x13
      else s.getMem q := by
  simp only [capStored, SymState.toState_getMem, capStore.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, UnOp.eval, BinOp.eval, BitVec.add_zero]
  rfl

/-- The capped entry: TopHash's four doublewords, with the label also left in x16. -/
structure CapEntry (s u : MachineState) (a : BitVec 256) (l r : Word) (m : Nat) : Prop where
  out : u.getReg .x8 = TopHash.slot s
  key : (u.getReg .x16).toNat = a.toNat % 2^120 % m
  lo : u.getMem (TopHash.slot s) = a.extractLsb' 0 64
  hi : u.getMem (TopHash.slot s + 8) = high a
  left : extractWord32 (u.getMem (TopHash.slot s + 16)) 0 = l.truncate 32
  right : extractWord32 (u.getMem (TopHash.slot s + 16)) 1 = r.truncate 32
  label : (extractWord32 (u.getMem (TopHash.slot s + 24)) 0).toNat = a.toNat % 2^120 % m
  twin : extractWord32 (u.getMem (TopHash.slot s + 24)) 1 = 0
  kept : RegsPreserved [.x8,.x9,.x16,.x19] s u
  mem : ∀ p : Word, p.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ p.toNat →
    u.getMem p = s.getMem p

theorem Parsed.capEntry {a : BitVec 256} {l r : Word} {m : Nat} (data : Parsed t s a l r)
    (space : Space s) (fit : Uniform2752.JoinLabel.Fits m)
    (modEq : TopHash.modulus s = Uniform2752.JoinLabel.divisor m) (p : Word) :
    CapEntry s (capStored s p) a l r m := by
  have ne (d e : Word) (h : d ≠ e) : TopHash.slot s + d ≠ TopHash.slot s + e :=
    fun eq => h ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (h : 0 ≠ d) : TopHash.slot s ≠ TopHash.slot s + d := by
    simpa using ne 0 d h
  have bound := (Nat.mod_lt (a.toNat % 2^120) fit.1).trans_le fit.2.1
  have res : (residue (TopHash.modulus s) (s.getReg .x13) (s.getReg .x14)).toNat =
      a.toNat % 2^120 % m := by
    rw [data.x13, data.x14, modEq]; exact residue_eq fit a
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · rw [← res]; rfl
  · rw [cap_mem, if_neg (ne0 _ (by decide)), if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)), if_pos rfl, data.x13]
  · rw [cap_mem, if_neg (ne _ _ (by decide)), if_neg (ne _ _ (by decide)), if_pos rfl, data.x15]
  · rw [cap_mem, if_neg (ne _ _ (by decide)), if_pos rfl, low_half', data.left]
  · rw [cap_mem, if_neg (ne _ _ (by decide)), if_pos rfl, halves',
      (WordMem.extractWord32_replaceWord32_same _ _).2, data.right]
  · rw [cap_mem, if_pos rfl, low_half', BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, res, Nat.mod_eq_of_lt (by omega : a.toNat % 2^120 % m < 2^32)]
  · rw [cap_mem, if_pos rfl, halves']
    exact (WordMem.extractWord32_replaceWord32_same _ _).2
  · intro q hq
    have out (d : Word) (hd : d.toNat < 32) : q ≠ TopHash.slot s + d := by
      have := space.dest.hi
      have small : MEMORY_BYTES < 2^64 := by decide
      intro e
      rw [e, BitVec.toNat_add_of_lt (by omega)] at hq
      omega
    rw [cap_mem, if_neg (out _ (by decide)), if_neg (out _ (by decide)),
      if_neg (out _ (by decide)), if_neg (by rintro rfl; omega)]

/-- The matched block, offsets 90 to 131 of an owner window. -/
def pairWords90 : List (BitVec 32) :=
  [0x24620063] ++ (TopHash.code.drop 35).take 24 ++ capStoreWords

theorem front_of (p : Word) (blk : CodeAt im p pairWords90) : PairFront im (p - 136) := by
  have e (k : Nat) (c : Word) (hc : c = BitVec.ofNat 64 (4*k)) : p - 136 + (136 + c) = p + c := by
    subst hc; bv_omega
  refine ⟨fun s pc => ⟨576,?_⟩,?_,fun s pc => ?_,?_,?_⟩
  · refine (CodeAt.fetch_at blk 0 _ rfl s ?_).trans rfl
    rw [pc]; bv_omega
  · have sub := CodeAt.sub blk 1 12 (by decide)
    rw [show p - 136 + 140 = p + BitVec.ofNat 64 (4*1) by bv_omega]
    exact sub
  · refine (CodeAt.fetch_at blk 13 0x73 rfl s ?_).trans decode_ecall
    rw [pc]; bv_omega
  · have sub := CodeAt.sub blk 14 1 (by decide)
    rw [show p - 136 + 192 = p + BitVec.ofNat 64 (4*14) by bv_omega]
    exact sub
  · have sub := CodeAt.sub blk 15 10 (by decide)
    rw [show p - 136 + 196 = p + BitVec.ofNat 64 (4*15) by bv_omega]
    exact sub

theorem store_of (p : Word) (blk : CodeAt im p pairWords90) : CodeAt im (p + 100) capStoreWords :=
  CodeAt.sub blk 25 17 (by decide)

#print axioms front_of
#print axioms Parsed.capEntry
#print axioms capSteps
#print axioms PairFront.call
#print axioms PairFront.reply
end Alias29.U2752.LogHeads.Bucket.Site.S11
