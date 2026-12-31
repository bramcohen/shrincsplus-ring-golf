import TopBatchCode2752

/-! The stable in-place filter in the HT3 batch pass. Each list entry
is a pointer to a record. A nonzero TWIN field drops that pointer. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000

variable {im : Image} {p : Word} {s t : MachineState} {i d n a v : Nat}

theorem stepNext (hc : CodeAt im p code) (k : Nat) {inst : Instr}
    (pc : s.pc = atPC p k) (step : ordinaryStep s (.base inst) = some (t.setPC (s.pc+4)))
    (dec : code[k]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 (t.setPC (atPC p (k+1))) := by
  rw [← plusPC, ← pc]
  exact op hc k pc step dec cost

theorem stepAdd (s : MachineState) (r : Reg) (x : Nat) (off : BitVec 12)
    (h : s.getReg r = w x) (delta : signExtend12 off = 4) :
    ordinaryStep s (.base (.ADDI r r off)) =
      some ((s.setReg r (w (x+4))).setPC (s.pc+4)) := by
  rw [classify_sound (m := .alu r .add (.reg r) (.imm (signExtend12 off))) rfl,
    Micro.exec, Src.eval, Src.eval, BinOp.eval, delta, h]
  exact congrArg (fun v => some ((s.setReg r v).setPC (s.pc + 4))) (bv_ofNat_add x 4)

/-- The signer also installs the 13 instructions at indices 4–16
and 52–64 in six other trees. Their surrounding branches differ. -/
abbrev Slice (im : Image) (p : Word) (start : Nat) :=
  CodeAt im (atPC p start) ((code.drop start).take 13)

theorem sliceOp {start : Nat} (hc : Slice im p start) (k : Nat) {inst : Instr}
    (pc : s.pc = atPC p k) (step : ordinaryStep s (.base inst) = some t)
    (dec : ((code.drop start).take 13)[k-start]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) (le : start ≤ k := by decide) :
    Steps im s 1 1 t := by
  have here : s.pc = atPC (atPC p start) (k-start) := by
    rw [pc,atPC,atPC,atPC,BitVec.add_assoc,bv_ofNat_add,← Nat.mul_add,Nat.add_sub_of_le le]
  cases e : ((code.drop start).take 13)[k-start]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have hf : fetch im s = some (.base inst) := (CodeAt.fetch_at hc _ _ e s here).trans dec
    exact (Steps.step hf step (.refl _)).of_eq rfl cost

theorem sliceNext {start : Nat} (hc : Slice im p start) (k : Nat) {inst : Instr}
    (pc : s.pc = atPC p k) (step : ordinaryStep s (.base inst) = some (t.setPC (s.pc+4)))
    (dec : ((code.drop start).take 13)[k-start]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) (le : start ≤ k := by decide) :
    Steps im s 1 1 (t.setPC (atPC p (k+1))) := by
  rw [← plusPC, ← pc]
  exact sliceOp hc k pc step dec cost le

def filterClob : List Reg := [.x8,.x13,.x14,.x15]

private theorem checkEnd (hc : Slice im p 52) (pc : s.pc = atPC p 55)
    (cur : s.getReg .x8 = w i) (stop : s.getReg .x9 = w n)
    (hi : i ≤ 2^24) (hn : n ≤ 2^24) :
    Steps im s 1 1 (s.setPC (if i < n then atPC p 56 else atPC p 63)) := by
  refine sliceOp hc 55 (inst := .BGEU .x8 .x9 32) pc ?_ rfl rfl
  rw [classify_sound (m := .branch .geu .x8 .x9 32) rfl, Micro.exec, CmpOp.eval, cur, stop,
    BitVec.ult, small hi, small hn, pc, plusPC]
  have jump : atPC p 55 + 32 = atPC p 63 := by unfold atPC; rw [BitVec.add_assoc]; rfl
  rw [jump]
  split_ifs <;> simp_all

private theorem scan (hc : Slice im p 52) (pc : s.pc = atPC p 55)
    (cur : s.getReg .x8 = w i) (stop : s.getReg .x9 = w n)
    (lt : i < n) (hn : n ≤ 2^24) (hi : Valid i) (ha : Valid (a+28))
    (ptr : read s i = a) (flag : read s (a+28) = v) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if v = 0 then atPC p 60 else atPC p 55) ∧
      t.getReg .x8 = w (i+4) ∧ t.getReg .x14 = w a ∧
      RegsPreserved [.x8,.x14,.x15] s t ∧ t.mem = s.mem := by
  have start := checkEnd hc pc cur stop (by omega) hn
  rw [if_pos lt] at start
  let u := s.setPC (atPC p 56)
  have readPtr := sliceNext hc 56 (s := u) rfl
    (ld u .x14 .x8 0 (b := i) (k := 0) cur rfl hi) rfl rfl
  let x := (u.setReg .x14 (w (read s i))).setPC (atPC p 57)
  have add := sliceNext hc 57 (s := x) rfl (stepAdd x .x8 i 4 cur rfl) rfl rfl
  let y := (x.setReg .x8 (w (i+4))).setPC (atPC p 58)
  have x14 : y.getReg .x14 = w a := congrArg w ptr
  have readFlag := sliceNext hc 58 (s := y) rfl (ld y .x15 .x14 28 (k := 28) x14 rfl ha) rfl rfl
  let z := (y.setReg .x15 (w (read s (a+28)))).setPC (atPC p 59)
  have branch : Steps im z 1 1
      (z.setPC (if v = 0 then atPC p 60 else atPC p 55)) := by
    refine sliceOp hc 59 (inst := .BNE .x15 .x0 (-16)) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x15 .x0 (-16)) rfl, Micro.exec, CmpOp.eval]
    have x15 : z.getReg .x15 = w v := congrArg w flag
    have test : (w v != (0 : Word)) = true ↔ v ≠ 0 := by
      have hv : v < 2^32 := flag ▸ (s.getWord32 (w (a+28))).isLt
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have jump : z.pc + (-16) = atPC p 55 := by
      change atPC p 59 + (-16) = _
      unfold atPC; rw [BitVec.add_assoc]; rfl
    rw [x15, show z.getReg .x0 = 0 from rfl, if_congr test rfl rfl, jump,
      show z.pc = atPC p 59 from rfl, plusPC]
    split_ifs <;> first | rfl | contradiction
  refine ⟨_, (((start.trans readPtr).trans add).trans readFlag).trans branch, rfl, rfl, x14, ?_, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

private theorem emit (hc : Slice im p 52) (pc : s.pc = atPC p 60)
    (out : s.getReg .x13 = w d) (value : s.getReg .x14 = w a) (valid : Valid d) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = atPC p 55 ∧ t.getReg .x13 = w (d+4) ∧
      RegsPreserved [.x13] s t ∧ t.mem = (put s d a).mem := by
  have write := sliceNext hc 60 pc (sw s .x13 .x14 0 (k := 0) out rfl valid value) rfl rfl
  let u := (put s d a).setPC (atPC p 61)
  have add := sliceNext hc 61 (s := u) rfl (stepAdd u .x13 d 4 out rfl) rfl rfl
  let v := (u.setReg .x13 (w (d+4))).setPC (atPC p 62)
  have loop : Steps im v 1 1 (v.setPC (atPC p 55)) := by
    refine sliceOp hc 62 (inst := .JAL .x0 (-28)) rfl ?_ rfl rfl
    change some (v.setPC (atPC p 62 + signExtend21 (-28))) = _
    unfold atPC; rw [BitVec.add_assoc]; rfl
  refine ⟨_, (write.trans add).trans loop, rfl, rfl, ?_, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

/-- Pointer and observed 32-bit TWIN flag, in the order presented by the
first pass. The flagged records lie wholly below the output array. -/
abbrev Items := List (Nat × Nat)

def Listed (s : MachineState) (below : Nat) : Nat → Items → Prop
  | _, [] => True
  | pos, (ptr,flag) :: rest =>
      read s pos = ptr ∧ Valid (ptr+28) ∧ ptr+32 ≤ below ∧
      read s (ptr+28) = flag ∧ Listed s below (pos+4) rest

def survivors : Items → List Nat
  | [] => []
  | (ptr,flag) :: rest =>
      if flag = 0 then ptr :: survivors rest else survivors rest

def Output (s : MachineState) : Nat → List Nat → Prop
  | _, [] => True
  | pos, ptr :: rest => read s pos = ptr ∧ Output s (pos+4) rest

/-- The loop writes only the retained prefix. Keep both word sizes
because the final retained pointer can share a word with a discarded one. -/
structure Compacted (s t : MachineState) (d : Nat) (xs : List Nat) : Prop where
  data : Output t d xs
  words : ∀ q, Valid q → (q < d ∨ d + 4*xs.length ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat + 8 ≤ d ∨ d + 4*xs.length ≤ z.toNat) → t.getMem z = s.getMem z

theorem read_congr (mem : t.mem = s.mem) (q : Nat) : read t q = read s q := by
  simp only [read, MachineState.getWord32, MachineState.getMem, mem]

theorem Listed.move {xs : Items} {d' : Nat} (h : Listed s d i xs)
    (al : i % 4 = 0) (bound : i + 4*xs.length ≤ 2^24) (le : d ≤ d')
    (same : ∀ q, Valid q → (q < d ∨ i ≤ q) → read t q = read s q) :
    Listed t d' i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨ptr,flag⟩ := x
    obtain ⟨load, valid, lo, test, rest⟩ := h
    rw [List.length_cons] at bound
    exact ⟨(same _ ⟨al,by omega⟩ (by omega)).trans load, valid, by omega,
      (same _ valid (by omega)).trans test,
      ih rest (by omega) (by omega) (fun q v hq => same q v (by omega))⟩

theorem Compacted.cons {xs : List Nat} {u : MachineState} (h : Compacted t u (d+4) xs)
    (mem : t.mem = (put s d a).mem) (hd : Valid d) (ha : a < 2^32) :
    Compacted s u d (a::xs) := by
  refine ⟨⟨?_, h.data⟩, ?_, ?_⟩
  · rw [h.words _ hd (by omega), read_congr mem, read_same _ _ ha]
  · intro q valid away
    rw [List.length_cons] at away
    rw [h.words _ valid (by omega), read_congr mem, read_other _ _ hd valid (by omega)]
  · intro z away
    rw [List.length_cons] at away
    rw [h.mem z (by omega)]
    exact (congrFun mem z).trans (mem_other s _ hd z (by omega))

def price (xs : Items) := 1 + 5*xs.length + 3*(survivors xs).length

/-- From `lone` to `filtered`. The output cursor never passes the
input cursor. Both 4-byte alignments of a pointer word are permitted. -/
theorem compact_at (hc : Slice im p 52) (pc : s.pc = atPC p 55)
    {xs : Items} (h : Listed s d i xs) (hi : i % 4 = 0) (hd : d % 4 = 0)
    (order : d ≤ i) (bound : i + 4*xs.length ≤ 2^24)
    (cur : s.getReg .x8 = w i) (out : s.getReg .x13 = w d)
    (stop : s.getReg .x9 = w (i + 4*xs.length)) :
    ∃ t, Steps im s (price xs) (price xs) t ∧ t.pc = atPC p 63 ∧
      t.getReg .x13 = w (d + 4*(survivors xs).length) ∧
      RegsPreserved filterClob s t ∧ Compacted s t d (survivors xs) := by
  induction xs generalizing s i d with
  | nil =>
    change s.getReg .x9 = w i at stop
    have done := checkEnd hc pc cur stop (by omega) bound
    rw [if_neg (Nat.lt_irrefl i)] at done
    exact ⟨_, done, rfl, out, fun _ _ => MachineState.getReg_setPC,
      trivial, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    obtain ⟨ptr, valid, lo, flag, rest⟩ := h
    rw [List.length_cons] at bound stop
    obtain ⟨u, step, jump, newCur, val, kept, mem⟩ :=
      scan hc pc cur stop (by omega) bound ⟨hi,by omega⟩ valid ptr flag
    have out' := (kept .x13 (by decide)).trans out
    have end' : u.getReg .x9 = w (i+4 + 4*xs.length) := by
      rw [kept _ (by decide), stop, show i+4*(xs.length+1) = i+4+4*xs.length by omega]
    by_cases eq : v = 0
    · rw [if_pos eq] at jump
      have legal : Valid d := ⟨hd, by omega⟩
      obtain ⟨y, save, head, pos, r, stored⟩ := emit hc jump out' val legal
      have copy : y.mem = (put s d a).mem := by
        rw [stored]
        simp only [put, MachineState.setWord32, MachineState.setMem, MachineState.getMem, mem]
      have later := rest.move (t := y) (d' := d+4) (by omega) (by omega) (by omega)
        (fun q ok outside => (read_congr copy q).trans (read_other _ _ legal ok (by omega)))
      obtain ⟨z, run, done, dst, regs, result⟩ := ih head later (by omega) (by omega) (by omega)
        (by omega) ((r _ (by decide)).trans newCur) pos ((r _ (by decide)).trans end')
      have all := kept.trans r (c := filterClob) (by decide) (by decide)
      have time : 5+3+price xs = price ((a,v)::xs) := by
        simp only [price, survivors, if_pos eq, List.length_cons]; omega
      refine ⟨z, ((step.trans save).trans run).of_eq time time, done, ?_,
        all.trans regs (fun _ h => h) (fun _ h => h), ?_⟩
      · simp only [survivors, if_pos eq, List.length_cons]
        rw [dst, show d+4+4*(survivors xs).length = d+4*((survivors xs).length+1) by omega]
      · rw [survivors, if_pos eq]
        exact result.cons copy legal (by omega)
    · rw [if_neg eq] at jump
      have later := rest.move (t := u) (d' := d) (by omega) (by omega) le_rfl
        (fun q _ _ => read_congr mem q)
      obtain ⟨z, run, done, dst, regs, result⟩ := ih jump later (by omega) hd (by omega)
        (by omega) newCur out' end'
      have time : 5 + price xs = price ((a,v)::xs) := by
        simp only [price, survivors, if_neg eq, List.length_cons]; omega
      refine ⟨z, (step.trans run).of_eq time time, done, ?_,
        kept.trans regs (by decide) (fun _ h => h), ?_⟩
      · rwa [survivors, if_neg eq]
      · rw [survivors, if_neg eq]
        exact ⟨result.data, fun q ok away => (result.words q ok away).trans (read_congr mem q),
          fun z away => (result.mem z away).trans (congrFun mem z)⟩

theorem compact (hc : CodeAt im p code) (pc : s.pc = atPC p 55)
    {xs : Items} (h : Listed s d i xs) (hi : i % 4 = 0) (hd : d % 4 = 0)
    (order : d ≤ i) (bound : i + 4*xs.length ≤ 2^24)
    (cur : s.getReg .x8 = w i) (out : s.getReg .x13 = w d)
    (stop : s.getReg .x9 = w (i + 4*xs.length)) :
    ∃ t, Steps im s (price xs) (price xs) t ∧ t.pc = atPC p 63 ∧
      t.getReg .x13 = w (d + 4*(survivors xs).length) ∧
      RegsPreserved filterClob s t ∧ Compacted s t d (survivors xs) := by
  exact compact_at (p := p) (CodeAt.sub hc 52 13 (by decide)) pc h hi hd order bound cur out stop

#print axioms compact

end Alias29.U2752.TopBatch

-- rss41002
