import SignRingEarlier

/-! Statement and proofs; built by the lead before landing.

The source bound of `earlier_of_bounds` for all three layers: the separate bounds on the packed bytes of
the mark values at the first states of the three layers (22, 21 and 22 indices) are the uniform bound
`2^121 * 131` at every layer and every index below its count. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
set_option autoImplicit false

variable {d s : MachineState} {p : Place}

theorem earlier_source_cases (pr : Prior p d s)
    (two : ∀ j, j < 22 →
      (OwnerCodec.bytes (Attached.markValue .ht2 pr.two.first j)).toNat < 2^121 * 131)
    (one : ∀ j, j < 21 →
      (OwnerCodec.bytes (Attached.markValue .ht1 pr.one.first j)).toNat < 2^121 * 131)
    (zero : ∀ j, j < 22 →
      (OwnerCodec.bytes (Attached.markValue .ht0 pr.zero.first j)).toNat < 2^121 * 131) :
    ∀ l j, j < Attached.count l →
      (OwnerCodec.bytes (Attached.markValue l (pr.first (Attached.lower l)) j)).toNat
        < 2^121 * 131 := by
  intro l j hj
  cases l
  · simp only [Attached.count] at hj
    simp only [Attached.lower, PathWire.Prior.first, Lower.byLayer]
    exact two j hj
  · simp only [Attached.count] at hj
    simp only [Attached.lower, PathWire.Prior.first, Lower.byLayer]
    exact one j hj
  · simp only [Attached.count] at hj
    simp only [Attached.lower, PathWire.Prior.first, Lower.byLayer]
    exact zero j hj

#print axioms earlier_source_cases
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
