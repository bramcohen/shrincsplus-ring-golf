import SignLogCapResume2752

/-! The join at 0x1450 after the failure write. See
docs/reduction/SignLogSlotSwitch2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

/-- Rejoin the scan with the updated counters, or leave at the reject
PC if either cap has been reached. -/
theorem retry_join {im : Image} {ready : Index} {i j : ℕ} {s : MachineState}
    (w : Windows im) (h : Hash) (a : AfterWrite ready i j s)
    (live : ∀ t, ready i j t → Active i j) :
    FixedSegment im h (fun t => if Active i j then ready i j t else t.pc = 0x136c)
      s 0 37 := by
  refine ((a.finish w h).bind (b' := 0) (o' := 0) ?_)
  intro t cut
  apply FixedSegment.next
  rcases cut with ok | ⟨off,pc⟩
  · rw [if_pos (live t ok)]
    exact ok
  · rw [if_neg off]
    exact pc

#print axioms retry_join
end Alias29.U2752.LogCap
