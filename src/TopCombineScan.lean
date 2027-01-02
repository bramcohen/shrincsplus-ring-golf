import TopCombineOld

/-! The old-pair loop visits the half-open interval from START to
COMPLETE at stride 32. A miss can take five or seven instructions. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {cb : Bool} {im : Image} {base : Word} {s t : MachineState}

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

end Alias29.U2752.TopCombine
