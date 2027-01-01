import SignLogCapScan2752
import SignLogRingDecode2752
import SignLogRingEntry2752
import SignLogHigh2752

/-! Instantiate the metadata comparison at a physical paid decoder
run and its normalized owner jump. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Stores.RingMeta (SameInputs)
open Attached.Route (Ring)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {entry tree old t d s v : MachineState} {p : Place} {n k i j : ℕ}
  {mark : Mark} {h : Hash} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}

theorem paid_inputs_guard (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (live : LogCap.ScanAt entry tree h mark fs i j old)
    (init : entry = initialState legacy2752 .sign input)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (newHigh : High (initialState legacy2752 .sign input) v)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (target : ℕ) : SameInputs s (ownerStart v sa a p target) ∧
      (ownerStart v sa a p target).getByte 5166 = s.getByte 5166 := by
  have oldHigh : High (initialState legacy2752 .sign input) old := by
    rw [← init]
    exact live.carry.high
  have base := (paid.keep .x2 (by decide)).trans live.target.state
  have words : Images.Check.Words t a := by
    unfold Images.Check.Words
    rw [paid.memory,paid.memory,paid.memory,paid.memory]
    exact ⟨(LogCap.call live).answer a 0 (by decide),(LogCap.call live).answer a 1 (by decide),
      (LogCap.call live).answer a 2 (by decide),(LogCap.call live).answer a 3 (by decide)⟩
  have before : FieldConstants t := by
    apply ((FieldConstants.initial input).keep oldHigh).keep
    intro q hq
    apply paid.outside
    refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd hq (by decide)
  have after : FieldConstants (pay v sa a p) :=
    ((FieldConstants.initial input).keep newHigh).keep fun q hq => pay_above v sa a p q (by omega)
  have norm : Images.Check.Words (pay v sa a p) a := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨bits,digits⟩ := RingDigits.matching base rfl words norm before after
  obtain ⟨w,prior,_⟩ := Stores.to_attached paid.pc base
  have row := (PathWire.owner_words paid.pc base prior paid.args words.1).2
  rw [Stores.attached_eq paid.pc base prior] at row
  have endpoint : d = decode t := Stores.attached_eq' paid.pc base run
  refine ⟨ring_inputs ring input oldHigh newHigh pick ?_ ?_ ?_ target,?_⟩
  · rw [endpoint]
    exact bits
  · rw [endpoint]
    exact row.symm
  · rw [endpoint]
    exact fun i hi => digits i (by omega)
  · change extractByte ((ownerStart v sa a p target).getMem 5160) 6 = extractByte (s.getMem 5160) 6
    rw [ownerStart,install_low _ _ _ _ 5160 (by decide),
      ring.fields _ (by unfold Attached.Route.Fields; decide),endpoint]
    exact digits 46 (by decide)

theorem paid_inputs (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (live : LogCap.ScanAt entry tree h mark fs i j old)
    (init : entry = initialState legacy2752 .sign input)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (newHigh : High (initialState legacy2752 .sign input) v)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (target : ℕ) : SameInputs s (ownerStart v sa a p target) := by
  exact (paid_inputs_guard input live init paid run ring newHigh pick sa target).1

#print axioms paid_inputs_guard
#print axioms paid_inputs
end Alias29.U2752.SignerLog.Scan.TargetStages
