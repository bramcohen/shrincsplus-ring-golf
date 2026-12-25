import OutputSaltBits2752
import OutputSaltCode2752

/-! §3.2 and §3.7. The register inputs are the same two limbs as in
the tag-3 request. The writer forms the masks by shifting the XOR
difference. It needs neither a mask table nor pre-shifted operands. -/

namespace Alias29.U2752.SaltWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Pack (addr)
set_option autoImplicit false

structure Input (s : MachineState) (r : Salt) : Prop where
  low : s.getReg .x8 = lo r
  high : s.getReg .x9 = hi r

structure Ready (s : MachineState) (r : Salt) : Prop extends Input s r where
  ptr : s.getReg .x12 = 4096

/-- This straight-line block contains only single-cycle instructions. -/
structure Run (im : Image) (s t : MachineState) (c : Code) : Prop where
  steps : Steps im s c.length c.length t
  pc : t.pc = s.pc + BitVec.ofNat 64 (4*c.length)

variable {im : Image} {s t u : MachineState} {a b : Code} {r : Salt}

theorem Run.trans (x : Run im s t a) (y : Run im t u b) : Run im s u (a ++ b) := by
  constructor
  · rw [List.length_append]
    exact x.steps.trans y.steps
  · rw [y.pc, x.pc, List.length_append, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem first (h : CodeAt im s.pc (a ++ b)) : CodeAt im s.pc a := by
  have front := CodeAt.sub h 0 a.length (by simp)
  simpa using front

theorem Run.next (x : Run im s t a) (h : CodeAt im s.pc (a ++ b)) : CodeAt im t.pc b := by
  rw [x.pc]
  have suffix := CodeAt.sub h a.length b.length (by simp)
  rwa [List.drop_left, List.take_length] at suffix

/-- Shift the salt to x6. An interior offset in the low limb also
uses x7 to carry bits from the high limb. -/
def select (k : Nat) : Code :=
  if k = 0 then [shift 0x45313 0]
  else if k < 64 then
    [shift 0x45313 (BitVec.ofNat 6 k), shift 0x49393 (BitVec.ofNat 6 (64-k)), 0x00736333]
  else [shift 0x4d313 (BitVec.ofNat 6 (k-64))]

private theorem small {n : Nat} (h : n < 64) : (BitVec.ofNat 6 n).toNat = n :=
  Nat.mod_eq_of_lt h

private theorem select_run {k : Nat} (hc : CodeAt im s.pc (select k))
    (src : Ready s r) (hk : k < 92) :
    ∃ t, Run im s t (select k) ∧ Ready t r ∧ t.mem = s.mem ∧ t.getReg .x6 = pick r k := by
  unfold select pick at *
  split_ifs at hc ⊢ with zero inside
  · let t := execInstrBr s (.SRLI .x6 .x8 0)
    refine ⟨t, ⟨.step ((hc.fetch s rfl).trans (shifts 0).1) rfl (.refl _), rfl⟩,
      ⟨⟨src.low, src.high⟩, src.ptr⟩, rfl, ?_⟩
    change s.getReg .x8 >>> (0 : Nat) = _
    simp [src.low]
  · let v := execInstrBr s (.SRLI .x6 .x8 (BitVec.ofNat 6 k))
    let w := execInstrBr v (.SLLI .x7 .x9 (BitVec.ofNat 6 (64-k)))
    let t := execInstrBr w (.OR .x6 .x6 .x7)
    have run : Steps im s 3 3 t := .step ((hc.fetch s rfl).trans (shifts _).1) rfl
      (.step ((hc.tail.fetch v rfl).trans (shifts _).2.2.1) rfl
        (.step (hc.tail.tail.fetch w rfl) rfl (.refl _)))
    refine ⟨t, ⟨run, ?_⟩, ⟨⟨src.low, src.high⟩, src.ptr⟩, rfl, ?_⟩
    · change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · change (s.getReg .x8 >>> (BitVec.ofNat 6 k).toNat) |||
        (s.getReg .x9 <<< (BitVec.ofNat 6 (64-k)).toNat) = _
      rw [src.low, src.high, small inside, small (by omega)]
  · let t := execInstrBr s (.SRLI .x6 .x9 (BitVec.ofNat 6 (k-64)))
    refine ⟨t, ⟨.step ((hc.fetch s rfl).trans (shifts _).2.1) rfl (.refl _), rfl⟩,
      ⟨⟨src.low, src.high⟩, src.ptr⟩, rfl, ?_⟩
    change s.getReg .x9 >>> (BitVec.ofNat 6 (k-64)).toNat = _
    rw [src.high, small (by omega)]

/-- LD, SRLI, XOR, SLLI, SRLI, XOR, SD. The difference is clipped
to the interval [d,e) before combining it with the original word. -/
def patch (j d e : Nat) : Code :=
  [load j, shift 0x2d393 (BitVec.ofNat 6 d), 0x0063c3b3,
    shift 0x39393 (BitVec.ofNat 6 (64-(e-d))),
    shift 0x3d393 (BitVec.ofNat 6 (64-e)), 0x0072c2b3, store j]

private theorem patch_run {j d e : Nat} (hc : CodeAt im s.pc (patch j d e))
    (src : Ready s r) (range : j < 344) (lt : d < e) (top : e ≤ 64) :
    ∃ t, Run im s t (patch j d e) ∧ Ready t r ∧
      ∀ w, t.getMem w = if w = addr 80 j then
        replace (s.getMem w) (s.getReg .x6) d e else s.getMem w := by
  obtain ⟨ld, sd, dst⟩ := access range s src.ptr
  have valid := Pack.access (base := 80) (by decide) (by decide) range
  let a := execInstrBr s (.LD .x5 (baseReg j) (disp j))
  let b := execInstrBr a (.SRLI .x7 .x5 (BitVec.ofNat 6 d))
  let c := execInstrBr b (.XOR .x7 .x7 .x6)
  let m := execInstrBr c (.SLLI .x7 .x7 (BitVec.ofNat 6 (64-(e-d))))
  let n := execInstrBr m (.SRLI .x7 .x7 (BitVec.ofNat 6 (64-e)))
  let v := execInstrBr n (.XOR .x5 .x5 .x7)
  let t := execInstrBr v (.SD (baseReg j) .x5 (disp j))
  have dst' := (access range v src.ptr).2.2
  have loadOK : memoryArgumentsValid s (.LD .x5 (baseReg j) (disp j)) = true := by
    change accessValid (s.getReg (baseReg j) + signExtend12 (disp j)) 8 = true
    rwa [dst]
  have storeOK : memoryArgumentsValid v (.SD (baseReg j) .x5 (disp j)) = true := by
    change accessValid (v.getReg (baseReg j) + signExtend12 (disp j)) 8 = true
    rwa [dst']
  have run : Steps im s 7 7 t := by
    unfold patch at hc
    refine .step (c := 6) (t := a) ((hc.fetch s rfl).trans ld) (if_pos loadOK) ?_
    refine .step (c := 5) (t := b) ((hc.tail.fetch a rfl).trans (shifts _).2.2.2.1) rfl ?_
    refine .step (c := 4) (t := c) (hc.tail.tail.fetch b rfl) rfl ?_
    refine .step (c := 3) (t := m) ((hc.tail.tail.tail.fetch c rfl).trans (shifts _).2.2.2.2.1) rfl ?_
    refine .step (c := 2) (t := n) ((hc.tail.tail.tail.tail.fetch m rfl).trans (shifts _).2.2.2.2.2) rfl ?_
    refine .step (c := 1) (t := v) (hc.tail.tail.tail.tail.tail.fetch n rfl) rfl ?_
    exact .step ((hc.tail.tail.tail.tail.tail.tail.fetch v rfl).trans sd)
      (if_pos storeOK) (.refl _)
  refine ⟨t, ⟨run, ?_⟩, ⟨⟨src.low, src.high⟩, src.ptr⟩, ?_⟩
  · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 28#64
    simp only [BitVec.add_assoc]
    rfl
  · have value : v.getReg .x5 = replace (s.getMem (addr 80 j)) (s.getReg .x6) d e := by
      let old := s.getMem (s.getReg (baseReg j) + signExtend12 (disp j))
      change old ^^^ (((old >>> (BitVec.ofNat 6 d).toNat ^^^ s.getReg .x6) <<<
        (BitVec.ofNat 6 (64-(e-d))).toNat) >>> (BitVec.ofNat 6 (64-e)).toNat) = _
      unfold old replace
      rw [dst, small (by omega), small (by omega), small (by omega)]
    intro w
    change (if w == v.getReg (baseReg j) + signExtend12 (disp j)
      then v.getReg .x5 else s.getMem w) = _
    simp only [dst', value, beq_iff_eq]
    split
    · subst w; rfl
    · rfl

namespace Slice
variable (f : Slice)

/-- Fetch up to two limbs into x6, then update a single aligned word. -/
def chunk (j : Nat) := select (f.source j) ++ patch j (f.start j) (f.stop j)

theorem chunk_size (j : Nat) :
    (f.chunk j).length = if 0 < f.source j ∧ f.source j < 64 then 10 else 8 := by
  simp only [chunk, select, patch, List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> simp <;> omega

theorem chunk_run {j : Nat} (use : j ∈ f.words)
    (block : CodeAt im s.pc (f.chunk j)) (src : Ready s r) :
    ∃ t, Run im s t (f.chunk j) ∧ Ready t r ∧
      ∀ w, t.getMem w = if w = addr 80 j then f.update r j (s.getMem w) else s.getMem w := by
  obtain ⟨range, lt, top, limit⟩ := f.bounds use
  unfold chunk at block
  obtain ⟨u, pre, ready, mem, value⟩ := select_run (first block) src (by omega)
  obtain ⟨t, run, done, written⟩ := patch_run (pre.next block) ready range lt top
  refine ⟨t, pre.trans run, done, ?_⟩
  intro w
  rw [written, value, show u.getMem w = s.getMem w from congrFun mem w]
  rfl

end Slice

#print axioms Slice.chunk_run
#print axioms Slice.chunk_size
end Alias29.U2752.SaltWriter
