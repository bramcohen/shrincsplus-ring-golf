import TopCombineOld

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {cb : Bool} {im : Image} {base : Word} {s t : MachineState}

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def slot (s : MachineState) (i : Nat) := s.getReg .x8 + BitVec.ofNat 64 (32*i)

def cost (s : MachineState) : Nat → Nat
  | 0 => 0
  | i+1 => cost s i + ticks s (slot s i)

theorem bounds (s : MachineState) (n : Nat) : 5*n ≤ cost s n ∧ cost s n ≤ 7*n := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, ticks]
    split <;> omega

def Present (s : MachineState) (i : Nat) :=
  (slot s i).ult (s.getReg .x9) = true ∧ span (slot s i) 32

def Skipped (s : MachineState) (n : Nat) :=
  ∀ i < n, Present s i ∧ ¬ agrees s (slot s i)

theorem skip_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 335) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps im s (cost s n) (cost s n) t ∧ t.pc = addrAt cb base 335 ∧ Stable s t ∧
      t.getReg .x8 = slot s n ∧ t.getReg .x9 = s.getReg .x9 := by
  induction n with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨⟨⟨.refl _ _, rfl⟩, rfl, rfl, rfl⟩,rfl⟩,rfl,rfl,rfl⟩, ?_, rfl⟩
    rw [slot, Nat.mul_zero, BitVec.add_zero]
  | succ n ih =>
    obtain ⟨u, st, here, same, pos, lim⟩ := ih (fun i hi => no i (by omega))
    obtain ⟨⟨more, valid⟩, diff⟩ := no n (by omega)
    have miss : ¬ agrees u (u.getReg .x8) := by
      rw [agrees, pos, same.read, same.read, same.ptrL, same.ptrR]
      exact diff
    obtain ⟨v, run, next, frame, inc, last⟩ :=
      old_skip_shared c here (by rw [before, pos, lim]; exact more) (by rw [pos]; exact valid) miss
    have count : ticks u (u.getReg .x8) = ticks s (slot s n) := by
      rw [ticks, pos, same.read, same.ptrL]; rfl
    rw [count] at run
    refine ⟨v, st.trans run, next, same.trans frame, ?_, last.trans lim⟩
    rw [inc, pos, slot, slot, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem skip (c : Code im base) (pc : s.pc = loc base 335) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps im s (cost s n) (cost s n) t ∧ t.pc = loc base 335 ∧ Stable s t ∧
      t.getReg .x8 = slot s n ∧ t.getReg .x9 = s.getReg .x9 :=
  skip_shared c.flow pc no

/-- Search terminates either at matched (a new pair) or at use with
the address of the first matching old slot. The former does not read
past COMPLETE, even for an empty range. -/
theorem scan_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 335)
    (n : Nat) (space : span (s.getReg .x8) (32*n))
    (last : (s.getReg .x9).toNat = (s.getReg .x8).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+1 ∧ Stable s t ∧
      ((Skipped s n ∧ k = cost s n + 1 ∧ t.pc = addrAt cb base 240 ∧ t.getReg .x8 = slot s n) ∨
       ∃ i < n, Skipped s i ∧ agrees s (slot s i) ∧ k = cost s i + 5 ∧
         t.pc = addrAt cb base 342 ∧ t.getReg .x8 = slot s i) := by
  classical
  obtain ⟨align, bound⟩ := space
  unfold MEMORY_BYTES at bound
  have addr (i : Nat) (hi : i ≤ n) : (slot s i).toNat = (s.getReg .x8).toNat + 32*i := by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (i : Nat) (hi : i < n) : Present s i := by
    simp only [Present, BitVec.ult, decide_eq_true_eq, span, MEMORY_BYTES, addr i hi.le]
    omega
  by_cases someHit : ∃ i < n, agrees s (slot s i)
  · let i := Nat.find someHit
    obtain ⟨hi, hit⟩ := Nat.find_spec someHit
    have prev : Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi), fun eq => Nat.find_min someHit hj ⟨lt_trans hj hi,eq⟩⟩
    obtain ⟨u, st, here, same, pos, lim⟩ := skip_shared c pc prev
    obtain ⟨more, valid⟩ := present i hi
    have found : agrees u (u.getReg .x8) := by
      rw [agrees, pos, same.read, same.read, same.ptrL, same.ptrR]
      exact hit
    obtain ⟨v, run, next, frame, chosen⟩ :=
      old_hit_shared c here (by rw [before, pos, lim]; exact more) (by rw [pos]; exact valid) found
    have upper := (bounds s i).2
    exact ⟨v, _, st.trans run, by unfold i at *; omega, same.trans frame,
      .inr ⟨i, hi, prev, hit, rfl, next, chosen.trans pos⟩⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    obtain ⟨u, st, here, same, pos, lim⟩ := skip_shared c pc prev
    have stop : before u = false := by
      simp [before, BitVec.ult, pos, lim, addr n le_rfl, last]
    have upper := (bounds s n).2
    exact ⟨_, _, st.trans (new_pair_shared c here stop), by omega,
      ⟨⟨⟨⟨same.regs,same.mem⟩,same.mode,same.kids,same.limit⟩,same.left⟩,
        same.right,same.ptrL,same.ptrR⟩, .inl ⟨prev,rfl,rfl,pos⟩⟩

theorem scan (c : Code im base) (pc : s.pc = loc base 335)
    (n : Nat) (space : span (s.getReg .x8) (32*n))
    (last : (s.getReg .x9).toNat = (s.getReg .x8).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+1 ∧ Stable s t ∧
      ((Skipped s n ∧ k = cost s n + 1 ∧ t.pc = loc base 240 ∧ t.getReg .x8 = slot s n) ∨
       ∃ i < n, Skipped s i ∧ agrees s (slot s i) ∧ k = cost s i + 5 ∧
         t.pc = loc base 342 ∧ t.getReg .x8 = slot s i) :=
  scan_shared c.flow pc n space last

def used (s : MachineState) := read s (s.getReg .x4 + 52)
def stop (s : MachineState) := read s (s.getReg .x4 + 56)
def moreSpace (s : MachineState) := (used s + 4).ult (stop s)
def inserted (s : MachineState) (p : Word) :=
  (s.setWord32 (used s) (p.truncate 32)).setWord32 (s.getReg .x4 + 52) ((used s + 4).truncate 32)

structure Room (s : MachineState) : Prop where
  frame : span (s.getReg .x4) 64
  out : span (used s) 4
  separate : (s.getReg .x4).toNat + 64 ≤ (used s).toNat

private theorem Room.fields (r : Room s) :
    (s.getReg .x4 + 52).toNat % 4 = 0 ∧ (s.getReg .x4 + 56).toNat % 4 = 0 ∧
    s.getReg .x4 + 52 ≠ used s ∧ used s ≠ s.getReg .x4 + 56 ∧
    s.getReg .x4 + 52 ≠ s.getReg .x4 + 56 := by
  obtain ⟨a,b⟩ := r.frame
  have bound := r.separate
  unfold MEMORY_BYTES at b
  have pos : (s.getReg .x4 + 52).toNat = (s.getReg .x4).toNat + 52 := by
    rw [BitVec.toNat_add, show (52 : Word).toNat = 52 by rfl, Nat.mod_eq_of_lt (by omega)]
  have endPos : (s.getReg .x4 + 56).toNat = (s.getReg .x4).toNat + 56 := by
    rw [BitVec.toNat_add, show (56 : Word).toNat = 56 by rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> intro eq <;> have h := congrArg BitVec.toNat eq <;> omega

structure Saved (s t : MachineState) (p : Word) : Prop where
  mem : t.mem = (inserted s p).mem
  ptr : t.getWord32 (used s) = p.truncate 32
  cursor : t.getWord32 (s.getReg .x4 + 52) = (used s + 4).truncate 32
  keep : ∀ a : Word, a.toNat % 4 = 0 → a ≠ used s → a ≠ s.getReg .x4 + 52 →
    t.getWord32 a = s.getWord32 a

theorem saved {p : Word} (r : Room s) (mem : t.mem = (inserted s p).mem) : Saved s t p := by
  obtain ⟨a,_,ne,_,_⟩ := r.fields
  have reads (q : Word) : t.getWord32 q = (inserted s p).getWord32 q := by
    rw [MachineState.getWord32, MachineState.getMem, mem]; rfl
  refine ⟨mem, ?_, ?_, ?_⟩
  · rw [reads, inserted, WordMem.getWord32_setWord32_ne _ _ _ _ a r.out.1 ne,
      WordMem.getWord32_setWord32_same]
  · rw [reads, inserted, WordMem.getWord32_setWord32_same]
  · intro q al h k
    rw [reads, inserted, WordMem.getWord32_setWord32_ne _ _ _ _ a al k.symm,
      WordMem.getWord32_setWord32_ne _ _ _ _ r.out.1 al h.symm]

theorem reuse_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 342) (r : Room s) :
    let k := if moreSpace s then 6 else 7
    ∃ t, Steps im s k k t ∧ t.pc = addrAt cb base (if moreSpace s then 324 else 351) ∧
      RegsPreserved [.x8,.x9] s t ∧ Saved s t (s.getReg .x8) ∧
      t.getReg .x9 = used s + 4 ∧ t.getReg .x8 = stop s := by
  let a := (s.setReg .x9 (used s)).setPC (addrAt cb base 343)
  let b := (a.setWord32 (used s) ((s.getReg .x8).truncate 32)).setPC (addrAt cb base 344)
  let d := (b.setReg .x9 (used s + 4)).setPC (addrAt cb base 345)
  let e := (d.setWord32 (s.getReg .x4 + 52) ((used s + 4).truncate 32)).setPC (addrAt cb base 346)
  let f := (e.setReg .x8 (stop s)).setPC (addrAt cb base 347)
  have first : Steps im s 1 1 a := c.load 342 .x9 .x4 52 (by cases cb <;> exact ⟨rfl,rfl⟩) pc
    (r.frame.access 52 (by decide) (by decide))
  have put := c.store 343 .x9 .x8 0 (by cases cb <;> exact ⟨rfl,rfl⟩) (s := a) rfl (r.out.access 0 (by decide) (by decide))
  rw [show a.getReg .x9 + 0 = a.getReg .x9 from BitVec.add_zero _] at put
  have write : Steps im a 1 1 b := put
  have inc : Steps im b 1 1 d := c.add 344 .x9 .x9 4 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
  have setUsed : Steps im d 1 1 e := c.store 345 .x4 .x9 52 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (r.frame.access 52 (by decide) (by decide))
  have both : Saved s e (s.getReg .x8) := saved r rfl
  obtain ⟨_,al,_,ne,neq⟩ := r.fields
  have unchanged : read e (e.getReg .x4 + 56) = stop s :=
    congrArg (fun w => BitVec.zeroExtend 64 w) (both.keep _ al ne.symm neq.symm)
  have load := c.load 346 .x8 .x4 56 (by cases cb <;> exact ⟨rfl,rfl⟩) (s := e) rfl (r.frame.access 56 (by decide) (by decide))
  rw [unchanged] at load
  have readStop : Steps im e 1 1 f := load
  have run := (((first.trans write).trans inc).trans setUsed).trans readStop
  have regs : RegsPreserved [.x8,.x9] s f := by
    intro q hq
    cases q <;> first | rfl | exact absurd hq (by decide)
  have test := c.test 347 324 .ltu .x9 .x8 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) (s := f) rfl
  rw [show CmpOp.ltu.eval (f.getReg .x9) (f.getReg .x8) = moreSpace s from rfl] at test
  dsimp only
  cases h : moreSpace s with
  | true =>
    rw [h] at test
    exact ⟨_, run.trans test, rfl, regs, saved r rfl, rfl, rfl⟩
  | false =>
    rw [h] at test
    have jump := c.jump 348 351 (by cases cb <;> rfl) (s := f.setPC (addrAt cb base 348)) rfl
    exact ⟨_, (run.trans test).trans jump, rfl, regs, saved r rfl, rfl, rfl⟩

theorem reuse (c : Code im base) (pc : s.pc = loc base 342) (r : Room s) :
    let k := if moreSpace s then 6 else 7
    ∃ t, Steps im s k k t ∧ t.pc = loc base (if moreSpace s then 324 else 351) ∧
      RegsPreserved [.x8,.x9] s t ∧ Saved s t (s.getReg .x8) ∧
      t.getReg .x9 = used s + 4 ∧ t.getReg .x8 = stop s :=
  reuse_shared c.flow pc r

end Alias29.U2752.TopCombine
