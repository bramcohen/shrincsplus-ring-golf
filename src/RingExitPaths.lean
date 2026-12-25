import RingAttemptFrame

/-! §3.7. Returning from the reference ring to the signing loop.

The image and its section tables are excluded. The statements below
use the public write ranges of Pre.Prepared and Ring.Reached, with
a separate premise for the few-time search and its surrounding code.
The instructions, spill map and x16 status at reload are obligations
for an image proof. In particular there is no step theorem here for
the missing code from word 217 to the reloads. -/

namespace Alias29.Images.Ring.Exit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv AttemptFrame

variable {s v start w a b u t : MachineState}

/-- The reference stack starts at the beginning of signData. -/
abbrev sp : Word := 0xff6000
theorem room : Room sp := by unfold Room; decide

/-- Reads for Loop.State and the retained top-tree guard. The middle
interval combines the top cells with the row and pair masks. -/
def Live (z : Word) :=
  z.toNat < 4096 ∨ (327680 ≤ z.toNat ∧ z.toNat < 423680) ∨
    (0xde0000 ≤ z.toNat ∧ z.toNat < 0xfcfb00) ∨ 0xff6000 ≤ z.toNat

def Kept (s t : MachineState) := ∀ z : Word, Live z → t.getMem z = s.getMem z

/-- Pre.ranges at the reference stack pointer, including ADDR_UB. -/
def preWrites := [(0x1000,0x1060), (0x1360,0x1378), (0x1600,0x1780), (0x3600,0x38d0),
  (0x4000,0x41a0), (0x6400,0x6728), (0x4900,0x4900 + 152), (0xff6000-208,0xff6000)]

theorem through217 (pre : Outside preWrites s v) (ptr : v.getReg .x2 = sp)
    (entry : Outside [(4096,4120), stack (v.getReg .x2)] v start)
    (body : Body start w) : Kept s w ∧ Saved sp start w := by
  refine ⟨?_, body.saved room⟩
  intro z hz
  refine ((body.frame entry) z ?_).trans (pre z ?_)
  · rw [ptr]
    simp only [stack, writes, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, show sp.toNat = 0xff6000 by rfl]
    unfold Live at hz
    omega
  · simp only [preWrites, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    unfold Live at hz
    omega

/-- Unchecked setup and teardown around the search may use scratch and
the nested stack, but must leave the spills and live inputs alone. -/
def Around (s t : MachineState) :=
  Outside [(4096,327680), (423680,0xde0000), (0xfcfb00,0xff6000-112)] s t

theorem Around.trans (h : Around s v) (g : Around v t) : Around s t :=
  fun z hz => (g z hz).trans (h z hz)

/-- The search footprint from Saved.after_search suffices for this
stronger frame too. The few-time routine must establish it at k = 4,5,6. -/
theorem search {k : Nat} (height : 4 ≤ k ∧ k ≤ 6)
    (call : Outside [(4096,4192), (0xb8020 - 64*2^k + 64, 0xb8020 - 64*2^k + 64*2^k),
      (0x110000,0xdd3000), ((base sp).toNat - 144, (base sp).toNat)] a b) :
    Around a b := by
  intro z hz
  apply call
  have bound : 2^k ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) height.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, show (base sp).toNat = 0xff6000 - 112 by rfl] at hz ⊢
  omega

theorem Around.extend (h : Around w u) (first : Kept s w ∧ Saved sp start w) :
    Kept s u ∧ Saved sp start u := by
  refine ⟨fun z hz => (h z ?_).trans (first.1 z hz), first.2.after room h ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    unfold Live at hz
    omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, show (base sp).toNat = 0xff6000 - 112 by rfl]
    decide

/-- Byte equality includes both ends of the 40,960-byte signData array.
The word containing byte zero lies exactly at the restored stack pointer. -/
theorem Kept.data (h : Kept s t) (j : Nat) (hj : j < 40960) :
    t.getByte (BitVec.ofNat 64 (16736256+j)) = s.getByte (BitVec.ofNat 64 (16736256+j)) := by
  unfold MachineState.getByte
  rw [h _ (.inr (.inr (.inr ?_)))]
  rw [alignToDword_toNat, BitVec.toNat_ofNat]
  omega

/-- The word addressing expression in Hot.forbidden. -/
def maskWord (base key : Word) := ((key >>> (6 : Nat)) <<< (3 : Nat)) + base

theorem Kept.masks (h : Kept s t) (r : Fin 412) (y : Fin 512) :
    t.getMem (maskWord 393216 (BitVec.ofNat 64 r.val)) =
      s.getMem (maskWord 393216 (BitVec.ofNat 64 r.val)) ∧
    t.getMem (maskWord 397312 (BitVec.ofNat 64 (512*r.val+y.val))) =
      s.getMem (maskWord 397312 (BitVec.ofNat 64 (512*r.val+y.val))) := by
  have atMask (d x : Nat) (hd : 393216 ≤ d ∧ d ≤ 397312) (hx : x < 412 * 512) :
      Live (maskWord (BitVec.ofNat 64 d) (BitVec.ofNat 64 x)) := by
    refine .inr (.inl ?_)
    simp only [maskWord, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  exact ⟨h _ (atMask 393216 r.val (by decide) (by omega)),
    h _ (atMask 397312 _ (by decide) (by omega))⟩

/-- x8 and x9 feed Hot.stream, x18–x20 are the counters, x21 is the
pointer, x22 and x23 are the mask targets, and x24 and x25 identify
the row and slot needed by Loop.Missed. -/
def regs : List Reg := [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]

structure Same (s t : MachineState) : Prop where
  memory : Kept s t
  ptr : t.getReg .x2 = s.getReg .x2
  preserved : ∀ r ∈ regs, t.getReg r = s.getReg r

/-- Apply this with Hot.query to recover the stream at every counter. -/
theorem Same.stream (h : Same s t)
    (query : Word → Word → Word → Word → Word → Word → Word → Query) :
    query (t.getReg .x8) (t.getReg .x9) (t.getMem 48) (t.getMem 56) (t.getMem 64) (t.getMem 72) =
    query (s.getReg .x8) (s.getReg .x9) (s.getMem 48) (s.getMem 56) (s.getMem 64) (s.getMem 72) := by
  rw [h.preserved .x8 (by decide), h.preserved .x9 (by decide), h.memory 48 (.inl (by decide)),
      h.memory 56 (.inl (by decide)), h.memory 64 (.inl (by decide)), h.memory 72 (.inl (by decide))]

/-- PC-relative instruction premises leave image validation to the caller. -/
def At (image : Image) (pc : Word) (op : Instr) :=
  ∀ t : MachineState, t.pc = pc → fetch image t = some (.base op)

variable {image : Image} {pop : Word}

/-- Deallocate 112 bytes, then return through the restored x1. -/
theorem pop_return (hp : t.pc = pop) (ptr : t.getReg .x2 = base sp)
    (ra : t.getReg .x1 = 5060)
    (add : At image pop (.ADDI .x2 .x2 112))
    (ret : At image (pop+4) (.JALR .x0 .x1 0)) :
    Steps image t 2 2 ((t.setReg .x2 sp).setPC 5060) := by
  let z := (t.setReg .x2 sp).setPC (pop+4)
  have dealloc : ordinaryStep t (.base (.ADDI .x2 .x2 112)) = some z := by
    change some ((t.setReg .x2 (t.getReg .x2 + signExtend12 112)).setPC (t.pc+4)) = _
    rw [ptr,hp]
    rfl
  have jump : ordinaryStep z (.base (.JALR .x0 .x1 0)) =
      some ((t.setReg .x2 sp).setPC 5060) := by
    change some (z.setPC ((t.getReg .x1 + signExtend12 0) &&& ~~~1#64)) = _
    rw [ra]
    rfl
  exact .step (add t hp) dealloc (.step (ret z rfl) jump (.refl _))

/-- Each live register must be restored from a slot or already carry its
entry value. The loads must leave x16 intact. No particular assignment
or order of the LDs is inferred from the frame size. -/
structure Reload (image : Image) (v start u : MachineState) (reg : Slot → Reg)
    (ids : List Slot) (pop : Word) : Prop where
  ptr : u.getReg .x2 = base sp
  code : Code image (loads reg) pop ids u.pc
  valid : ∀ i ∈ ids, reg i ≠ .x0 ∧ reg i ≠ .x2
  skip16 : Reg.x16 ∉ ids.map reg
  spills : ∀ i ∈ ids, start.getMem (addr sp i) = v.getReg (reg i)
  live : ∀ r ∈ Reg.x1 :: regs, r ∉ ids.map reg → u.getReg r = v.getReg r
  add : At image pop (.ADDI .x2 .x2 112)
  ret : At image (pop+4) (.JALR .x0 .x1 0)

variable {ids : List Slot} {reg : Slot → Reg}

/-- s is the attempt at PC 5056, v the state entering bgs_sign, start
the initialized ring, u the point just before reloading. The memory
premise comes from through217 followed by Around.extend. -/
theorem Reload.run (r : Reload image v start u reg ids pop)
    (frame : Kept s u ∧ Saved sp start u) (stack : s.getReg .x2 = sp)
    (ra : v.getReg .x1 = 5060) (pre : ∀ q ∈ regs, v.getReg q = s.getReg q) :
    ∃ t, Steps image u (ids.length+2) (ids.length+2) t ∧ t.pc = 5060 ∧
      t.getReg .x16 = u.getReg .x16 ∧ t.mem = u.mem ∧ Same s t := by
  obtain ⟨z, run, pc, mem, vals, other⟩ :=
    frame.2.reload room ids r.ptr r.code r.valid r.spills
  have recover (q : Reg) (hq : q ∈ Reg.x1 :: regs) : z.getReg q = v.getReg q := by
    by_cases loaded : q ∈ ids.map reg
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp loaded
      exact vals i hi
    exact (other q loaded).trans (r.live q hq loaded)
  have ptr : z.getReg .x2 = base sp := by
    refine (other .x2 ?_).trans r.ptr
    rintro h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    exact (r.valid i hi).2 e
  have endRun := pop_return pc ptr ((recover _ List.mem_cons_self).trans ra) r.add r.ret
  refine ⟨_, run.trans endRun, rfl, other .x16 r.skip16, mem,
    fun a ha => (congrFun mem a).trans (frame.1 a ha), stack.symm, ?_⟩
  intro q hq
  have ne : Reg.x2 ≠ q := by rintro rfl; exact absurd hq (by decide)
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
  exact (recover q (List.mem_cons_of_mem _ hq)).trans (pre q hq)

/- The caller branches to the leaf-miss handler on zero. On success
it falls through to the call to ht_sign. As in Pre.Remaining, success
requires x16 = 1. The code proving that convention is still missing. -/
variable {α : Type}
def status : Option α → Word
  | none => 0
  | some _ => 1

def Target (off : BitVec 21) (z : MachineState) : Option α → Prop
  | none => z.pc = 5180
  | some _ => z.pc = 5064 + signExtend21 off ∧ z.getReg .x1 = 5068

def charge : Option α → Nat
  | none => 1
  | some _ => 2

theorem dispatch (out : Option α) (off : BitVec 21)
    (pc : t.pc = 5060) (value : t.getReg .x16 = status out) (h : Same s t)
    (branch : At image 5060 (.BEQ .x16 .x0 120))
    (call : ∀ x, out = some x → At image 5064 (.JAL .x1 off)) :
    ∃ z, Steps image t (charge out) (charge out) z ∧ z.mem = t.mem ∧
      Same s z ∧ Target off z out := by
  have take := branch t pc
  cases out with
  | none =>
    have op : ordinaryStep t (.base (.BEQ .x16 .x0 120)) = some (t.setPC 5180) := by
      change some (execInstrBr t (.BEQ .x16 .x0 120)) = _
      rw [execInstrBr, pc, value]
      rfl
    exact ⟨_, .step take op (.refl _), rfl, ⟨h.memory, h.ptr,
      fun r hr => MachineState.getReg_setPC.trans (h.preserved r hr)⟩, rfl⟩
  | some x =>
    have op : ordinaryStep t (.base (.BEQ .x16 .x0 120)) = some (t.setPC 5064) := by
      change some (execInstrBr t (.BEQ .x16 .x0 120)) = _
      rw [execInstrBr, pc, value]
      rfl
    let z := (t.setReg .x1 5068).setPC (5064 + signExtend21 off)
    have jal : ordinaryStep (t.setPC 5064) (.base (.JAL .x1 off)) = some z := rfl
    refine ⟨z, .step take op (.step (call x rfl _ rfl) jal (.refl _)), rfl,
      ⟨h.memory, h.ptr, ?_⟩, rfl, rfl⟩
    intro r hr
    have ne : Reg.x1 ≠ r := by rintro rfl; exact absurd hr (by decide)
    unfold z
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
    exact h.preserved r hr

/-- Keep the intermediate return state at PC 5060: this is where
Pre.Remaining stops on a miss. The caller steps are charged separately. -/
theorem Reload.exit (r : Reload image v start u reg ids pop)
    (frame : Kept s u ∧ Saved sp start u) (stack : s.getReg .x2 = sp)
    (ra : v.getReg .x1 = 5060) (pre : ∀ q ∈ regs, v.getReg q = s.getReg q)
    (out : Option α) (off : BitVec 21) (value : u.getReg .x16 = status out)
    (branch : At image 5060 (.BEQ .x16 .x0 120))
    (call : ∀ x, out = some x → At image 5064 (.JAL .x1 off)) :
    ∃ t z, Steps image u (ids.length+2) (ids.length+2) t ∧ t.pc = 5060 ∧
      t.getReg .x16 = status out ∧ Same s t ∧
      Steps image t (charge out) (charge out) z ∧ z.mem = u.mem ∧
      Same s z ∧ Target off z out := by
  obtain ⟨t, steps, pc, hx, mem, held⟩ := r.run frame stack ra pre
  obtain ⟨z, next, eq, same, result⟩ := dispatch out off pc (hx.trans value) held branch call
  exact ⟨t, z, steps, pc, hx.trans value, held, next, eq.trans mem, same, result⟩

#print axioms through217
#print axioms Around.trans
#print axioms search
#print axioms Around.extend
#print axioms Kept.data
#print axioms Kept.masks
#print axioms Same.stream
#print axioms pop_return
#print axioms Reload.run
#print axioms dispatch
#print axioms Reload.exit
end Alias29.Images.Ring.Exit
