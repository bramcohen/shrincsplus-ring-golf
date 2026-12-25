import Alias29Rv
import InitialStateStackPointer

/-! §3.7. Memory from entry to word 217 of the reference ring routine.

The hypotheses use the public conclusions of Ring.entry, Row.other,
the cursor's memory equality and Plan.Trace.outside. This keeps the
frame proof independent of the image and the excluded section tables.
The code at the spill and reload sites still needs to be checked against
the actual image, as does any intervening search. -/

namespace Alias29.Images.Ring.AttemptFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Same arguments as Dp.MemEqOutside. Intervals are half-open. -/
def Outside (rs : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ r ∈ rs, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → t.getMem a = s.getMem a

def stack (sp : Word) := (sp.toNat - 112, sp.toNat)

/-- The traversal can change the hash buffer, 46 routing words, sibling
slots and the two alternating buffers. Only entry may touch the spills. -/
def writes := [(4096,4192), (5184,5552), (8192,9688), (0xa8000,0xc8040)]

def Body (start reached : MachineState) := Outside writes start reached

def Frame (s reached : MachineState) :=
  Outside (stack (s.getReg .x2) :: writes) s reached

variable {s start a b reached u : MachineState} {sp : Word}

/-- After unpacking Reached.initial, apply this to the three local facts. -/
theorem body (rows : ∀ z : Word, (∀ j : Nat, j < 46 → z ≠ BitVec.ofNat 64 (5184 + 8*j)) →
      a.getMem z = start.getMem z)
    (cursor : b.mem = a.mem)
    (trace : ∀ z : Word, (z.toNat < 4096 ∨ 4192 ≤ z.toNat ∧ z.toNat < 8192 ∨
       9688 ≤ z.toNat ∧ z.toNat < 0xa8000 ∨ 0xc8040 ≤ z.toNat) →
       reached.getMem z = b.getMem z) :
    Body start reached := by
  intro z hz
  simp only [writes, List.forall_mem_cons] at hz
  refine (trace z (by omega)).trans ((congrFun cursor z).trans (rows z ?_))
  intro j hj e
  subst z
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 5184 + 8*j < 2^64 by omega)] at hz
  omega

theorem Body.frame (h : Body start reached)
    (entry : Outside [(4096,4120), stack (s.getReg .x2)] s start) : Frame s reached := by
  intro z hz
  rw [List.forall_mem_cons] at hz
  refine (h z hz.2).trans (entry z ?_)
  simp only [writes, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at hz ⊢
  omega

/-- The reference StackMS lower bound and physical memory limit. -/
def Room (sp : Word) :=
  sp.toNat % 8 = 0 ∧ 0xdd3000 + 112 ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES

/-- The loader gives the stronger bound needed to retain the entire
embedded image if x2 is preserved up to ring entry. -/
theorem room_of_start (sub : Submission) (input : Input sub.sizes .sign)
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (kept : sp = (initialState sub .sign input).getReg .x2) :
    Room sp ∧ sp.toNat = dataBase (sub.image .sign) ∧ 0xdd3000 + 144 + 112 ≤ sp.toNat := by
  rw [kept, initialState_getReg_sp]
  simp only [Room, BitVec.toNat_ofNat, dataBase, MEMORY_BYTES]
  unfold Image.byteSize MAX_PROGRAM_BYTES at small
  omega

/-- Includes the key and message words, both retry masks, and all words
above the original stack. -/
theorem Frame.keep (h : Frame s reached) (room : Room (s.getReg .x2)) (z : Word)
    (hz : z.toNat < 4096 ∨ 393216 ≤ z.toNat ∧ z.toNat < 423680 ∨
      (s.getReg .x2).toNat ≤ z.toNat) : reached.getMem z = s.getMem z := by
  apply h
  simp only [writes, stack, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  unfold Room at room
  omega

/-- Pre.RO_MS alone does not imply that the stack is below all image data.
Use the actual data base, or a smaller upper bound on x2. -/
theorem Frame.data (h : Frame s reached) (room : Room (s.getReg .x2))
    (image : Image) (below : (s.getReg .x2).toNat ≤ dataBase image)
    (j : Nat) (hj : j < image.data.length) (small : image.byteSize < MAX_PROGRAM_BYTES) :
    reached.getByte (BitVec.ofNat 64 (dataBase image + j)) =
    s.getByte (BitVec.ofNat 64 (dataBase image + j)) := by
  unfold MachineState.getByte
  rw [h.keep room _ (Or.inr (Or.inr ?_))]
  rw [alignToDword_toNat, BitVec.toNat_ofNat]
  unfold Image.byteSize MAX_PROGRAM_BYTES at small
  simp only [dataBase, MEMORY_BYTES] at below ⊢
  omega

/-! The 112-byte frame consists of fourteen aligned 64-bit slots. -/

abbrev Slot := Fin 14
def base (sp : Word) := BitVec.ofNat 64 (sp.toNat - 112)
def offset (i : Slot) := BitVec.ofNat 12 (8 * i.val)
def addr (sp : Word) (i : Slot) := base sp + signExtend12 (offset i)

/-- No wrap at either end of the allocation or in the signed immediate. -/
theorem slot_address (room : Room sp) (i : Slot) :
    (addr sp i).toNat = sp.toNat - 112 + 8*i.val ∧
    (base sp).toNat ≤ (addr sp i).toNat ∧ (addr sp i).toNat + 8 ≤ sp.toNat ∧
    accessValid (addr sp i) 8 = true := by
  have imm : ∀ i : Slot, (signExtend12 (offset i)).toNat = 8*i.val := by decide +kernel
  simp only [Room, MEMORY_BYTES] at room
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    addr, BitVec.toNat_add, base, BitVec.toNat_ofNat, imm]
  omega

def Saved (sp : Word) (s t : MachineState) :=
  ∀ i : Slot, t.getMem (addr sp i) = s.getMem (addr sp i)

theorem Saved.trans (h : Saved sp s start) (k : Saved sp start reached) : Saved sp s reached :=
  fun i => (k i).trans (h i)

theorem Body.saved (h : Body start reached) (room : Room sp) : Saved sp start reached := by
  intro i
  apply h
  simp only [writes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  have := (slot_address room i).1
  unfold Room at room
  omega

/-- A later call can use its own stack below the current frame and the
search heap and tables below MS_TAB_END. Its frame bound is explicit. -/
theorem Saved.after (h : Saved sp start reached) (room : Room sp) {rs : List (Nat × Nat)}
    (call : Outside rs reached u) (ends : ∀ r ∈ rs, r.2 ≤ (base sp).toNat) :
    Saved sp start u := by
  intro i
  exact (call _ fun r hr => .inr ((ends r hr).trans (slot_address room i).2.1)).trans (h i)

/-- The inputs are at 0xb8020 by Ring.heapReady. If the few-time call
uses this heap, the search tables and a nested stack, it preserves all
spills. The call's frame is an obligation for the implementation.
MsSpec3 applies only to table 3 and cannot provide it. -/
theorem Saved.after_search (h : Saved sp start reached) (room : Room sp)
    (k : Nat) (height : 4 ≤ k ∧ k ≤ 6)
    (call : Outside [(4096,4192), (0xb8020 - 64*2^k + 64, 0xb8020 - 64*2^k + 64*2^k),
      (0x110000,0xdd3000), ((base sp).toNat - 144, (base sp).toNat)] reached u) :
    Saved sp start u := by
  apply h.after room call
  have tips : 2^k ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) height.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [Room, MEMORY_BYTES] at room
  simp only [base, BitVec.toNat_ofNat]
  omega

/-! Conditional instruction steps for any register assignment and order.
The fetch premises let an image proof specify exactly which slots are
saved or restored. The two lists need not have the same order. -/

def stores (reg : Slot → Reg) (i : Slot) : Instruction := .base (.SD .x2 (reg i) (offset i))
def loads (reg : Slot → Reg) (i : Slot) : Instruction := .base (.LD (reg i) .x2 (offset i))

def Code (image : Image) (op : Slot → Instruction) (last : Word) : List Slot → Word → Prop
  | [], pc => pc = last
  | i :: ids, pc => (∀ t : MachineState, t.pc = pc → fetch image t = some (op i)) ∧
      Code image op last ids (pc + 4)

variable {image : Image} {last : Word} {reg : Slot → Reg}

theorem spill (room : Room sp) (ids : List Slot) (ptr : s.getReg .x2 = base sp)
    (code : Code image (stores reg) last ids s.pc) :
    ∃ t, Steps image s ids.length ids.length t ∧ t.pc = last ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ i ∈ ids, t.getMem (addr sp i) = s.getReg (reg i)) ∧
      (∀ z, (∀ i ∈ ids, z ≠ addr sp i) → t.getMem z = s.getMem z) := by
  induction ids generalizing s with
  | nil => exact ⟨s, .refl _, code, fun _ => rfl, by simp, fun _ _ => rfl⟩
  | cons i ids ih =>
    obtain ⟨here, next⟩ := code
    let v := (s.setMem (addr sp i) (s.getReg (reg i))).setPC (s.pc + 4)
    have regs (r : Reg) : v.getReg r = s.getReg r := by cases r <;> rfl
    have op : ordinaryStep s (stores reg i) = some v := by
      have ok : memoryArgumentsValid s (.SD .x2 (reg i) (offset i)) = true := by
        change accessValid (s.getReg .x2 + signExtend12 (offset i)) 8 = true
        rw [ptr]
        exact (slot_address room i).2.2.2
      change (if memoryArgumentsValid s (.SD .x2 (reg i) (offset i)) then
        some (execInstrBr s (.SD .x2 (reg i) (offset i))) else none) = _
      rw [if_pos ok, execInstrBr, ptr]
      rfl
    obtain ⟨t, steps, pc, keep, vals, outside⟩ := ih (s := v) ((regs .x2).trans ptr) next
    have write : Steps image s 1 1 v := .step (here s rfl) op (.refl _)
    refine ⟨t, (write.trans steps).of_eq (by simp [Nat.add_comm]) (by simp [Nat.add_comm]),
      pc, fun r => (keep r).trans (regs r), ?_, ?_⟩
    · intro j hj
      by_cases hj' : j ∈ ids
      · exact (vals j hj').trans (regs _)
      have eq := (List.mem_cons.mp hj).resolve_right hj'
      subst j
      rw [outside]
      · simp [v]
      intro k hk he
      have e := congrArg BitVec.toNat he
      rw [(slot_address room i).1, (slot_address room k).1] at e
      exact hj' ((show k = i from Fin.ext (by omega)) ▸ hk)
    · intro z hz
      refine (outside z (fun j hj => hz j (List.mem_cons_of_mem _ hj))).trans ?_
      simp [v, MachineState.getMem_setMem_ne (hz i List.mem_cons_self)]

/-- Each LD restores its original value. A later load of a different
register cannot undo it. x0 discards writes and x2 is the base register. -/
theorem Saved.reload (kept : Saved sp start u) (room : Room sp) (ids : List Slot)
    (ptr : u.getReg .x2 = base sp)
    (code : Code image (loads reg) last ids u.pc)
    (valid : ∀ i ∈ ids, reg i ≠ .x0 ∧ reg i ≠ .x2)
    (saved : ∀ i ∈ ids, start.getMem (addr sp i) = s.getReg (reg i)) :
    ∃ t, Steps image u ids.length ids.length t ∧ t.pc = last ∧ t.mem = u.mem ∧
      (∀ i ∈ ids, t.getReg (reg i) = s.getReg (reg i)) ∧
      (∀ r, r ∉ ids.map reg → t.getReg r = u.getReg r) := by
  induction ids generalizing u with
  | nil => exact ⟨u, .refl _, code, rfl, by simp, fun _ _ => rfl⟩
  | cons i ids ih =>
    obtain ⟨here, next⟩ := code
    let v := (u.setReg (reg i) (s.getReg (reg i))).setPC (u.pc + 4)
    have mem : v.mem = u.mem := by unfold v; cases reg i <;> rfl
    have keep (r : Reg) (ne : reg i ≠ r) : v.getReg r = u.getReg r := by
      simp [v, MachineState.getReg_setReg_ne _ _ _ _ ne]
    have op : ordinaryStep u (loads reg i) = some v := by
      have ok : memoryArgumentsValid u (.LD (reg i) .x2 (offset i)) = true := by
        change accessValid (u.getReg .x2 + signExtend12 (offset i)) 8 = true
        rw [ptr]
        exact (slot_address room i).2.2.2
      change (if memoryArgumentsValid u (.LD (reg i) .x2 (offset i)) then
        some (execInstrBr u (.LD (reg i) .x2 (offset i))) else none) = _
      rw [if_pos ok, execInstrBr, ptr, ← addr, kept i, saved i List.mem_cons_self]
    obtain ⟨hz, hs⟩ := valid i List.mem_cons_self
    obtain ⟨t, steps, pc, mt, vals, other⟩ := ih (u := v)
      (fun j => (congrFun mem _).trans (kept j)) ((keep .x2 hs).trans ptr) next
      (fun j hj => valid j (List.mem_cons_of_mem _ hj))
      (fun j hj => saved j (List.mem_cons_of_mem _ hj))
    have read : Steps image u 1 1 v := .step (here u rfl) op (.refl _)
    refine ⟨t, (read.trans steps).of_eq (by simp [Nat.add_comm]) (by simp [Nat.add_comm]),
      pc, mt.trans mem, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | rest
      · by_cases h : reg j ∈ ids.map reg
        · obtain ⟨k, hk, eq⟩ := List.mem_map.mp h
          rw [← eq, vals k hk]
        rw [other _ h]
        exact (MachineState.getReg_setPC).trans (MachineState.getReg_setReg_eq hz)
      · exact vals _ rest
    · intro r hr
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      exact (other r hr.2).trans (keep _ (Ne.symm hr.1))

namespace Example

/-- A six-word test program independent of the signing image. Save x8
and x9 in the outermost slots, zero both, then reload in reverse order. -/
def program : Image :=
  ⟨[0x00813023, 0x06913423, 0x00000413, 0x00000493, 0x06813483, 0x00013403], []⟩

def layout (i : Slot) : Reg := if i = 0 then .x8 else .x9

theorem roundTrip (room : Room sp) (ptr : s.getReg .x2 = base sp) (pc : s.pc = 0x1000) :
    ∃ t, Steps program s 6 6 t ∧ t.pc = 0x1018 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getMem (addr sp 0) = s.getReg .x8 ∧ t.getMem (addr sp 13) = s.getReg .x9 := by
  have storesAt : Code program (stores layout) 0x1008 [0,13] s.pc := by
    rw [pc]
    refine ⟨?_, ?_, rfl⟩ <;> intro t ht <;> rw [fetch, ht] <;> rfl
  obtain ⟨x, first, pcx, regs, slots, _⟩ := spill room _ ptr storesAt
  let y := (x.setReg .x8 0).setPC 0x100c
  let z := (y.setReg .x9 0).setPC 0x1010
  have sx : fetch program x = some (.base (.ADDI .x8 .x0 0)) := by rw [fetch, pcx]; rfl
  have sy : fetch program y = some (.base (.ADDI .x9 .x0 0)) := by
    rw [fetch, show y.pc = 0x100c by rfl]
    rfl
  have clear : Steps program x 2 2 z := by
    have op : ordinaryStep x (.base (.ADDI .x8 .x0 0)) = some y := by
      change some ((x.setReg .x8 0).setPC (x.pc + 4)) = _
      rw [pcx]
      rfl
    exact .step sx op (.step sy rfl (.refl _))
  have kept : Saved sp x z := fun _ => rfl
  have loadsAt : Code program (loads layout) 0x1018 [13,0] z.pc := by
    rw [show z.pc = 0x1010 by rfl]
    refine ⟨?_, ?_, rfl⟩ <;> intro t ht <;> rw [fetch, ht] <;> rfl
  obtain ⟨t, last, pct, mem, restored, other⟩ := kept.reload (s := s) room _
    ((regs .x2).trans ptr) loadsAt (by decide +kernel) (fun i hi => slots i (by simpa [or_comm] using hi))
  refine ⟨t, (first.trans clear).trans last, pct, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r ∈ [13,0].map layout
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact restored i hi
    rw [other r hr, ← regs]
    cases r <;> first | rfl | exact False.elim (hr (by decide))
  · exact (congrFun mem _).trans (slots 0 (by decide))
  · exact (congrFun mem _).trans (slots 13 (by decide))

end Example

#print axioms body
#print axioms Body.frame
#print axioms room_of_start
#print axioms Frame.keep
#print axioms Frame.data
#print axioms slot_address
#print axioms Saved.trans
#print axioms Body.saved
#print axioms Saved.after
#print axioms Saved.after_search
#print axioms spill
#print axioms Saved.reload
#print axioms Example.roundTrip
end Alias29.Images.Ring.AttemptFrame
