import SignCounterPaths

/-! An instruction fixture for the two counter tails, not a signer.
The skip and retry share the index update, backward branch and reject
exit. The tests use both reference scan limits and 26 rejection slots. -/

namespace Alias29.U2752.SignLoop.Counter.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

def image : Image :=
  ⟨[0x00000013,               -- 4096  return target
    0x001a0a13, 0x01900293,   -- 4100  retry, increment x20 and load 25
    0x0142e863,               -- 4108  BLTU x5, x20, +16
    0x00190913,               -- 4112  skip enters here, increment x18
    0xff3966e3,               -- 4116  BLTU x18, x19, -20
    0x0040006f,               -- 4120  JAL x0, +4
    0x00100293, 0x00100513,   -- 4124  HALT 1
    0x00000073], []⟩

def pc (retry : Bool) : Word := if retry then 4100 else 4112

theorem code (retry : Bool) : Code image (pc retry) 4096 4124 .x5 26 retry := by
  cases retry
  · exact ⟨by simp, ⟨rfl, 8172, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ => ⟨by decide, rfl, ⟨25, rfl, rfl⟩, ⟨16, rfl, rfl⟩⟩,
      ⟨rfl, 8172, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

def limit (long : Bool) : Nat := if long then 2^26 else 2^25

def state (long retry : Bool) (n k : Nat) : MachineState :=
  (((initialMachine.setReg .x18 (BitVec.ofNat 64 (limit long - (n+1)))).setReg
    .x19 (BitVec.ofNat 64 (limit long))).setReg
    .x20 (BitVec.ofNat 64 (26 - (k+1)))).setPC (pc retry)

variable (long retry : Bool) {n k : Nat}

theorem live (hn : n < limit long) (hk : k < 26) :
    regs.left 26 (n+1) (k+1) (state long retry n k) := by
  have fits : limit long < 2^64 := by cases long <;> decide
  change (BitVec.ofNat 64 (limit long - (n+1))).toNat + (n+1) =
    (BitVec.ofNat 64 (limit long)).toNat ∧
    (BitVec.ofNat 64 (26 - (k+1))).toNat + (k+1) = 26
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show limit long - (n+1) < 2^64 by omega),
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (show 26 - (k+1) < 2^64 by omega)]
  omega

/-- The last slot is still usable on a skip. The live retry has to
leave at least one slot for the next scan. -/
theorem returns (hn : n < limit long) (hk : k < 26) (more : n ≠ 0)
    (room : retry = true → k ≠ 0) :
    let cost := if retry then 5 else 2
    ∃ t, Steps image (state long retry n k) cost cost t ∧ t.pc = 4096 ∧
      (t.getReg .x18).toNat = limit long - n ∧
      (t.getReg .x20).toNat = 26 - (if retry then k else k+1) := by
  obtain ⟨t, run, last⟩ := (code retry).run rfl (by decide) (live long retry hn hk)
  rw [if_neg (show ¬empty retry n k from fun e => e.elim more fun p => room p.1 p.2)] at last
  refine ⟨t, ?_, last.pc, ?_, ?_⟩
  · cases retry
    · simpa [steps, more] using run
    · simpa [steps, more, room rfl] using run
  · have hi : (t.getReg .x18).toNat + n = (t.getReg .x19).toNat := last.left.1
    have lim : t.getReg .x19 = BitVec.ofNat 64 (limit long) := last.advance.2.1
    rw [lim, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show limit long < 2^64 by
      cases long <;> decide)] at hi
    omega
  · have hu : (t.getReg .x20).toNat + (if retry then k else k+1) = 26 := last.left.2
    omega

def rejects (long retry : Bool) (n k cost : Nat) :=
  ∀ (h : Hash) (fuel : Nat),
    let e := evalWithAnswerFn h (execute image (fuel + cost) (state long retry n k))
    e.exit = .failure ∧ e.compressions = 0 ∧ e.cycles = cost

/-- Skip on the last scan, retry on the last scan, retry on the
last slot, and simultaneous exhaustion. The slot test comes first. -/
theorem exits :
    rejects long false 0 0 6 ∧ rejects long true 0 1 9 ∧
    rejects long true 1 0 6 ∧ rejects long true 0 0 6 := by
  have zero : 0 < limit long := by cases long <;> decide
  have one : 1 < limit long := by cases long <;> decide
  exact ⟨(code false).rejects rfl (by decide) (live long false zero (k := 0) (by decide)) (.inl rfl),
    (code true).rejects rfl (by decide) (live long true zero (k := 1) (by decide)) (.inl rfl),
    (code true).rejects rfl (by decide) (live long true one (k := 0) (by decide)) (.inr ⟨rfl, rfl⟩),
    (code true).rejects rfl (by decide) (live long true zero (k := 0) (by decide)) (.inl rfl)⟩

#print axioms code
#print axioms returns
#print axioms exits
end Alias29.U2752.SignLoop.Counter.Example
