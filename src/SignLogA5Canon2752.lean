import SignLogA5Permit2752
import SignLogCanonCalls2752

/-! Recover the exact permission trace from a canonical call bound.
See SignLogA5Permit2752.md, "Recovering the list from a step bound". -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Reuse.Mask (Addr)
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {h : Hash} {C : MachineState → Prop} {a : Addr}
  {s t : MachineState} {e : ℕ}

theorem goodIff :
    good h C a s t e ↔
      Prefix image h C s t e ∧ Canon.Good image C h (ownerChecked a) s e := by
  constructor
  · rintro ⟨path,zs,tr,allowed⟩
    have eq := tr 0
    rw [Nat.zero_add] at eq
    change Canon.L image C h s e = zs ++ [] at eq
    rw [List.append_nil] at eq
    refine ⟨path,?_⟩
    unfold Canon.Good
    rw [eq]
    exact allowed
  · rintro ⟨path,allowed⟩
    refine ⟨path,Canon.L image C h s e,?_,allowed⟩
    have eq := congrArg Prod.fst (path 0)
    rw [Nat.zero_add] at eq
    change Canon.E image C h s e = t at eq
    intro k
    have splitAt := (Canon.calls_split (im := image) (cut := C) (h := h) e s k).1
    rw [eq,Nat.add_comm e k] at splitAt
    exact splitAt

theorem goodOfBound {b : ℕ} (path : Prefix image h C s t e) (room : e ≤ b)
    (allowed : Canon.Good image C h (ownerChecked a) s b) :
    good h C a s t e := by
  have longer : Canon.Good image C h (ownerChecked a) s (e + (b-e)) := by
    rw [Nat.add_sub_of_le room]
    exact allowed
  exact goodIff.mpr ⟨path,(Canon.good_of_split (n := e) (k := b-e) longer).1⟩

#print axioms goodIff
#print axioms goodOfBound
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
