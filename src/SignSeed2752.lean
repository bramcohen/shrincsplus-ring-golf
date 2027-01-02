import SignHistoryRetry

/-! The 2,752-byte signer's startup path from the exit of the narrow
row loop through the two stores just before resume. Check both blocks
against the image, including the seed ECALL at 0x11a0. -/

namespace Alias29.U2752.Signer.Scan.Seed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (seedCode setupCode)
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 700000

/-- Setup followed by SD x8,16(x2) and SD x9,24(x2). -/
def finishCode : List (BitVec 32) := setupCode ++ [0x00813823, 0x00913c23]

private theorem seed_at : CodeAt image 0x1154 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem finish_at : CodeAt image 0x11a4 finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev prepare.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.ld (.c 72#64))), (⟨none, 0x1028#64⟩, (.ld (.c 64#64))), (⟨none, 0x1020#64⟩, (.ld (.c 56#64))), (⟨none, 0x1018#64⟩, (.ld (.c 48#64))), (⟨none, 0x1010#64⟩, (.ld (.c 8#64))), (⟨none, 0x1008#64⟩, (.ld (.c 0#64))), (⟨none, 0x1000#64⟩, (.c 2#64))], []⟩, (.c 0x11a0#64), .ecall, 19, 19⟩
theorem prepare : (symRun {} seedCode 0x1154 20) = some prepare.res := by rfl
abbrev finish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1040#64))
  let e1 : E := (.ld (.c 0x1048#64))
  let e2 : E := (.bin .sll e1 (.c 36#64))
  let e3 : E := (.bin .srl e2 (.c 36#64))
  ⟨⟨{ RegFile.init with r5 := (.c 3#64), r8 := e0, r9 := e3, r10 := (.c 0x1000#64), r18 := (.c 0#64) }, [(⟨(some (.reg .x2)), 24#64⟩, e3), (⟨(some (.reg .x2)), 16#64⟩, e0), (⟨none, 0x1000#64⟩, (.c 3#64))], [.valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8]⟩, (.c 0x11cc#64), .fuel, 10, 10⟩
theorem finish : (symRun {} finishCode 0x11a4 10) = some finish.res := by rfl

def request (s : MachineState) := prepare.res.toState s
def reply (s : MachineState) (a : BitVec 256) := writeHash (request s) a
def done (s : MachineState) (a : BitVec 256) := finish.res.toState (reply s a)

variable {entry s t : MachineState} {h : Hash}

/-- Only the first two key words and the four message words must
survive the earlier tree and counts routines for this query. -/
theorem call (pc : s.pc = 0x1154)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) :
    Call image s (request s) 19 19 (seed entry) := by
  have words : Packet entry (request s) 2 (entry.getMem 0) (entry.getMem 8) :=
    ⟨⟨rfl, same 48 (by decide), same 56 (by decide), same 64 (by decide),
      same 72 (by decide), rfl⟩, same 0 (by decide), same 8 (by decide)⟩
  exact seed_call (symRun_sound prepare seed_at s pc True.intro)
    ⟨symRun_ecall prepare seed_at s True.intro rfl, rfl, rfl, rfl, rfl⟩ words

theorem setup (state : s.getReg .x2 = 0x18d0) (a : BitVec 256) :
    Steps image (reply s a) 10 10 (done s a) := by
  have ok : finish.res.obligs (reply s a) := by
    change accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]; decide
  exact symRun_sound finish finish_at (reply s a) rfl ok

private theorem stores (state : s.getReg .x2 = 0x18d0) (a : BitVec 256) (p : Word) :
    (done s a).getMem p =
      if p = 0x18e8 then (a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
      else if p = 0x18e0 then a.extractLsb' 0 64
      else if p = 4096 then 3 else (reply s a).getMem p := by
  change (if p = s.getReg .x2 + 24 then (a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
    else if p = s.getReg .x2 + 16 then a.extractLsb' 0 64
    else if p = 4096 then 3 else (reply s a).getMem p) = _
  rw [state]
  rfl

/-- The only writes are the request, the reply and the two seed limbs. -/
theorem frame (state : s.getReg .x2 = 0x18d0) (a : BitVec 256) (p : Word)
    (out : p.toNat < 4096 ∨ 4192 ≤ p.toNat) (lo : p ≠ 0x18e0) (hi : p ≠ 0x18e8) :
    (done s a).getMem p = s.getMem p := by
  rw [stores state, if_neg hi, if_neg lo, if_neg (by rintro rfl; exact absurd out (by decide)),
    reply, writeHash, show (request s).getReg .x12 = 4160 by rfl]
  simp only [MachineState.getMem_setPC, MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd out (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd out (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd out (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd out (by decide))]
  apply memEval_frame
  simp only [prepare.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
    simp only [Addr.eval] at out <;> exact absurd out (by decide)

/-- The first entry at resume, before the shared reloads of x8 and x9.
The answer words and the reusable header are still in the HASH buffer. -/
structure Ready (entry : MachineState) (h : Hash) (s t : MachineState) : Prop where
  pc : t.pc = 0x11cc
  state : t.getReg .x2 = 0x18d0
  lo : t.getMem 0x18e0 = (h (seed entry)).extractLsb' 0 64
  hi : t.getMem 0x18e8 = ((h (seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  count : Counter t (h (seed entry)) 0
  header : Header entry t 3
  answer : ∀ j < 4, t.getMem (BitVec.ofNat 64 (4160+8*j)) =
    (h (seed entry)).extractLsb' (64*j) 64
  message : ∀ p ∈ [48,56,64,72], t.getMem p = entry.getMem p
  frame : ∀ p : Word, (p.toNat < 4096 ∨ 4192 ≤ p.toNat) → p ≠ 0x18e0 → p ≠ 0x18e8 →
    t.getMem p = s.getMem p

theorem ready (state : s.getReg .x2 = 0x18d0)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) (h : Hash) :
    Ready entry h s (done s (h (seed entry))) := by
  refine ⟨rfl, state, ?_, ?_, ⟨rfl,rfl,rfl⟩, ?_, ?_, ?_, frame state _⟩
  · rw [stores state]; rfl
  · rw [stores state]; rfl
  · constructor <;> rw [stores state]
    · rfl
    · exact same 48 (by decide)
    · exact same 56 (by decide)
    · exact same 64 (by decide)
    · exact same 72 (by decide)
    · rfl
  · intro j hj
    rw [stores state]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals rfl
  · intro p hp
    have msg := same p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      rw [frame state _ _ (by decide) (by decide) (by decide), msg]

/-- One seed query, with 19 ordinary cycles before it and 10 after. -/
theorem fixed (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) (h : Hash) :
    FixedSegment image h (Ready entry h s) s 1 29 := by
  refine ((call pc same).fixed h).bind (b' := 0) (o' := 10) ?_
  rintro _ rfl
  exact .steps (setup state _) (.next (ready state same h))

theorem piece (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) (h : Hash) :
    Piece image h (Ready entry h s) s 1 := ⟨29, fixed pc state same h⟩

/-- The concrete interpreter reaches the same state with any amount of
remaining fuel and charges exactly 159 cycles and one compression. -/
theorem execute (pc : s.pc = 0x1154) (state : s.getReg .x2 = 0x18d0)
    (same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel + 30) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel (done s (h (seed entry))))).charge 159 1 := by
  have run := (call pc same).execute h (fuel + 10)
  change evalWithAnswerFn h _ =
    (evalWithAnswerFn h (Riscv.execute image (fuel + 10) (reply s (h (seed entry))))).charge _ _ at run
  rw [(setup state _).execute fuel, evalWithAnswerFn_map, charge_charge] at run
  exact run

variable {mark : Uniform2752.Digest.Mark}

theorem Ready.counters (r : Ready entry h s t)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0) :
    t.getMem 0x18d0 = 0 ∧ t.getMem 0x18d8 = 0 :=
  ⟨(r.frame _ (by decide) (by decide) (by decide)).trans ix,
   (r.frame _ (by decide) (by decide) (by decide)).trans paid⟩

theorem Ready.tokens (r : Ready entry h s t)
    (tok : ∀ x : Uniform2752.Digest.Packet,
      (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val) :
    ∀ x : Uniform2752.Digest.Packet,
      (t.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val := by
  intro x
  rw [r.frame _ (by split <;> decide) (by split <;> decide) (by split <;> decide)]
  exact tok x

theorem Ready.high (r : Ready entry h s t) (p : Word) (hp : 0x18f0 ≤ p.toNat) :
    t.getMem p = s.getMem p :=
  r.frame p (by omega) (by rintro rfl; exact absurd hp (by decide))
    (by rintro rfl; exact absurd hp (by decide))

theorem Ready.table (r : Ready entry h s t) (tab : Alias29.Images.Hot.Table s) :
    Alias29.Images.Hot.Table t := by
  intro i hi
  refine Eq.trans ?_ (tab i hi)
  unfold MachineState.getWord32
  rw [r.high]
  rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
  omega

theorem Ready.bitmap (r : Ready entry h s t) (b : Bitmap.inv [] (Bitmap.mem s)) :
    Bitmap.inv [] (Bitmap.mem t) := by
  apply Bitmap.preserve b
  intro p hp
  unfold Bitmap.Region at hp
  exact r.high _ (by omega)

theorem Ready.limits (r : Ready entry h s t) (lim : Coordinates.Limits s) :
    Coordinates.Limits t :=
  lim.preserve (fun p hp => r.high p (by omega))

theorem Ready.saved (r : Ready entry h s t) (lim : Coordinates.Limits s) :
    Saved entry h t :=
  ⟨r.message, r.lo, r.hi, r.limits lim⟩

#print axioms call
#print axioms setup
#print axioms ready
#print axioms fixed
#print axioms piece
#print axioms execute
#print axioms Ready.counters
#print axioms Ready.tokens
#print axioms Ready.table
#print axioms Ready.bitmap
#print axioms Ready.saved
end Alias29.U2752.Signer.Scan.Seed
