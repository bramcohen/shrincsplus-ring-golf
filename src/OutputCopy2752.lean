import OutputStores2752

/-! A checked seven-instruction implementation of the final copy, from an
already serialized signature. The code is relocatable. It is a witness for
the store interface and makes no claim about the unpublished signer. -/

namespace Alias29.U2752.Pack.Copy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)

/-- LD t0, 0(a0) followed by SD t0, 0(a1), pointer advances,
countdown, BNE back to LD, then RET. -/
def code : List (BitVec 32) :=
  [0x00053283, 0x0055b023, 0x00850513, 0x00858593, 0xfff60613, 0xfe0616e3, 0x00008067]

variable {image : Image} {pc : Word} {s : MachineState}

private theorem nextAddr (base i : Nat) : addr base i + 8 = addr base (i+1) := by
  unfold addr
  rw [show base + 8*(i+1) = base + 8*i + 8 by omega, BitVec.ofNat_add _ 8]
  rfl

private theorem advance (block : CodeAt image pc code)
    (here : s.pc = pc+4+4) {n : Nat} (hn : n < 344)
    (count : s.getReg .x12 = BitVec.ofNat 64 (n+1)) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if n = 0 then pc+4+4+4+4+4+4 else pc) ∧
      t.getReg .x10 = s.getReg .x10 + 8 ∧ t.getReg .x11 = s.getReg .x11 + 8 ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧ t.getReg .x1 = s.getReg .x1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  unfold code at block
  let a := execInstrBr s (.ADDI .x10 .x10 8)
  let b := execInstrBr a (.ADDI .x11 .x11 8)
  let c := execInstrBr b (.ADDI .x12 .x12 (-1))
  have fa : fetch image s = some (.base (.ADDI .x10 .x10 8)) := by
    rw [block.tail.tail.fetch _ here]; rfl
  have pa : a.pc = s.pc + 4 := rfl
  have fb : fetch image a = some (.base (.ADDI .x11 .x11 8)) := by
    rw [block.tail.tail.tail.fetch _ (by rw [pa, here])]; rfl
  have pb : b.pc = a.pc + 4 := rfl
  have fc : fetch image b = some (.base (.ADDI .x12 .x12 (-1))) := by
    rw [block.tail.tail.tail.tail.fetch _ (by rw [pb, pa, here])]; rfl
  have pc' : c.pc = pc+4+4+4+4+4 := by
    change b.pc + 4 = _
    rw [pb, pa, here]
  have fd : fetch image c = some (.base (.BNE .x12 .x0 (-20))) := by
    rw [block.tail.tail.tail.tail.tail.fetch _ pc']; rfl
  have left : c.getReg .x12 = BitVec.ofNat 64 n := by
    change s.getReg .x12 + (-1#64) = _
    rw [count, BitVec.ofNat_add]
    exact add_neg_cancel_right _ _
  let d := execInstrBr c (.BNE .x12 .x0 (-20))
  have run : Steps image s 4 4 d :=
    .step fa (show ordinaryStep s _ = some a from rfl)
      (.step fb (show ordinaryStep a _ = some b from rfl)
      (.step fc (show ordinaryStep b _ = some c from rfl)
      (.step fd (show ordinaryStep c _ = some d from rfl) (.refl _))))
  have dst : d = c.setPC (if n = 0 then pc+4+4+4+4+4+4 else pc) := by
    unfold d
    rw [execInstrBr, left, pc', show c.getReg .x0 = 0 by rfl]
    by_cases h : n = 0
    · subst n; rfl
    have nz : BitVec.ofNat 64 n ≠ 0 := by
      intro e
      have q := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at q
      exact h q
    rw [if_neg h, if_pos (bne_iff_ne.mpr nz)]
    simp only [BitVec.add_assoc]
    change c.setPC (pc + 0) = _
    rw [add_zero]
  refine ⟨d, run, ?_⟩
  rw [dst]
  exact ⟨rfl, rfl, rfl, left, rfl, fun _ => rfl⟩

/-- The source must be disjoint from the destination. Only words still to
be loaded need to be known. The last iteration reaches the RET instruction. -/
private theorem copy (block : CodeAt image pc code) (src : Nat) (sig : Signature)
    (clear : 2832 ≤ src) (align : src % 8 = 0) (fits : src + 2752 ≤ MEMORY_BYTES)
    (i n : Nat) (sum : i + n = 344)
    (here : s.pc = if n = 0 then pc+4+4+4+4+4+4 else pc)
    (fromPtr : s.getReg .x10 = addr src i) (toPtr : s.getReg .x11 = addr 80 i)
    (counter : s.getReg .x12 = BitVec.ofNat 64 n)
    (words : ∀ j, i ≤ j → j < 344 → s.getMem (addr src j) = unpackWord sig j) :
    ∃ t, Writes image sig (List.range' i n) s (5*n+1) (5*n+1) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 := by
  induction n generalizing i s with
  | zero =>
    unfold code at block
    rw [if_pos rfl] at here
    let t := execInstrBr s (.JALR .x0 .x1 0)
    have ret : fetch image s = some (.base (.JALR .x0 .x1 0)) := by
      rw [block.tail.tail.tail.tail.tail.tail.fetch _ here]; rfl
    have run : Steps image s 1 1 t := .step ret rfl (.refl _)
    refine ⟨t, Writes.gap (k := 1) (c := 1) (m := 0) (d := 0) run (fun _ _ => rfl) (.nil t), ?_⟩
    change (s.getReg .x1 + 0) &&& ~~~1#64 = _
    rw [add_zero]
  | succ n ih =>
    have hi : i < 344 := by omega
    rw [if_neg (by omega)] at here
    let l := execInstrBr s (.LD .x5 .x10 0)
    have ld : fetch image s = some (.base (.LD .x5 .x10 0)) := by
      unfold code at block
      rw [block.fetch _ here]; rfl
    have read : ordinaryStep s (.base (.LD .x5 .x10 0)) = some l := by
      have valid : memoryArgumentsValid s (.LD .x5 .x10 0) = true := by
        change accessValid (s.getReg .x10 + 0) 8 = true
        rw [add_zero, fromPtr]
        exact access align fits hi
      change (if memoryArgumentsValid s (.LD .x5 .x10 0) then some l else none) = _
      rw [if_pos valid]
    have ldRun : Steps image s 1 1 l := .step ld read (.refl _)
    have sd : fetch image l = some (.base (.SD .x11 .x5 0)) := by
      unfold code at block
      rw [block.tail.fetch _ (show l.pc = pc+4 by change s.pc + 4 = _; rw [here])]
      rfl
    have dst : l.getReg .x11 + signExtend12 0 = addr 80 i := by
      change s.getReg .x11 + 0 = _
      rw [add_zero, toPtr]
    have data : l.getReg .x5 = unpackWord sig i := by
      change s.getMem (s.getReg .x10 + 0) = _
      rw [add_zero, fromPtr, words i le_rfl hi]
    let v := put l sig i
    have atPC : v.pc = pc+4+4 := by
      change s.pc + 4 + 4 = _
      rw [here]
    obtain ⟨w, next, br, a0, a1, a2, ra, mem⟩ :=
      advance (s := v) block atPC (show n < 344 by omega) counter
    have source : w.getReg .x10 = addr src (i+1) := by
      rw [a0]
      exact (congrArg (· + 8) fromPtr).trans (nextAddr src i)
    have target : w.getReg .x11 = addr 80 (i+1) := by
      rw [a1]
      exact (congrArg (· + 8) toPtr).trans (nextAddr 80 i)
    have unread : ∀ j, i+1 ≤ j → j < 344 → w.getMem (addr src j) = unpackWord sig j := by
      intro j low high
      have ne : addr src j ≠ addr 80 i := by
        intro e
        have eq := congrArg BitVec.toNat e
        rw [addr_nat fits high, addr_nat (by decide) hi] at eq
        omega
      rw [mem]
      change ((l.setMem (addr 80 i) (unpackWord sig i)).setPC _).getMem _ = _
      rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne ne]
      exact words j (by omega) high
    obtain ⟨t, rest, out⟩ := ih (i+1) (by omega) br source target a2 unread
    refine ⟨t, ?_, ?_⟩
    · rw [List.range'_succ, show 5*(n+1)+1 = 1+(4+(5*n+1)) by omega]
      exact .gap ldRun (fun _ _ => rfl) (.sd hi sd dst data
        (.gap next (fun _ _ => mem _) rest))
    · rw [out, ra]
      rfl

/-- The concrete program copies the serialized input, then returns to the
address in x1 (with the low bit cleared). All accesses are checked. -/
theorem run (block : CodeAt image pc code) (src : Nat) (sig : Signature)
    (clear : 2832 ≤ src) (align : src % 8 = 0) (fits : src + 2752 ≤ MEMORY_BYTES)
    (here : s.pc = pc) (fromPtr : s.getReg .x10 = BitVec.ofNat 64 src)
    (toPtr : s.getReg .x11 = 80) (counter : s.getReg .x12 = 344)
    (prepared : readBuffer s src 2752 = sig) :
    ∃ t, Steps image s 2065 2065 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readOutput size layout .sign t = sig := by
  have words := (read_iff s src 344 sig align fits).mp prepared
  obtain ⟨t, trace, ret⟩ := copy (s := s) block src sig clear align fits 0 344 rfl
    here fromPtr toPtr counter (fun j _ hj => words j hj)
  rw [← List.range_eq_range'] at trace
  have result := trace.bounded (.refl _) (by decide) (by decide)
  exact ⟨t, result.1, ret, result.2.2.2⟩

#print axioms run
end Alias29.U2752.Pack.Copy
