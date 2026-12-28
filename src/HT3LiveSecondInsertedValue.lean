import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the two doublewords of the new record hold
the packed value. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_value {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) :
    (u.getMem 0x48f7f8).toNat + 2^64 * (u.getMem (0x48f7f8 + 8)).toNat =
      a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120 := by
  obtain ⟨x,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,rest⟩ := done.scan
  obtain ⟨y,parsed,slot,entry⟩ := fresh.saved
  have read (p : Word) (ne : p ≠ Frames.addr 257) : u.getMem p = x.getMem p := by
    rw [rest p (by rw [fresh.frame,b.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same p
    · omega
  have pos := slot.trans tab.slot
  have val := entry.value
  rw [pos] at val
  rw [read _ (by decide),read _ (by decide)]
  exact val

#print axioms SecondPair.inserted_value
end Alias29.U2752.HT3.Launch
