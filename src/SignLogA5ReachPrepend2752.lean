import SignLogA5ReachLocal2752
import SignLogA5ScanCut2752

/-! Stable frame and zero-block prefix for the diagonal turns. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerPass (ownerRegion)
set_option autoImplicit false

theorem FrameWord.owner {q : Word} (hq : FrameWord q) : ownerRegion q := by
  unfold ownerRegion
  rcases hq with (((d|d)|d|(rfl|rfl)|pack)|cell)|reg|rfl|rfl|rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Signer.Scan.SavedPath.region at d
    omega
  · decide
  · decide
  · have := pack.bounds
    omega
  · have := cell.bounds
    omega
  · have := history_band reg
    omega
  · decide
  · decide
  · decide

#print axioms FrameWord.owner
end Alias29.U2752.LogCap

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.LogCap.OwnerPass (slots pad)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {x : Paid} {h : Height} {s u a : MachineState} {b o B O n : ℕ}

theorem Turn.prepend (tail : Turn x h a u b o) (run : Charge x.h s u 0 n)
    (same : slots u = slots s) (small : pad u = pad s) (hb : b ≤ B) (ho : n+o ≤ O) :
    Turn x h a s B O := by
  obtain ⟨v,c,d,bill,stop|next⟩ := tail
  · exact ⟨v,0+c,n+d,run.trans bill,.inl ⟨stop.1,by omega,by omega⟩⟩
  obtain ⟨fr,num,low,i,j,le,cap,out⟩ := next
  refine ⟨v,0+c,n+d,run.trans bill,.inr ⟨fr,num.trans same,low.trans small,i,j,
    by omega,by omega,?_⟩⟩
  rcases out with ⟨atV,lt⟩|offer
  · exact .inl ⟨atV,by omega⟩
  · exact .inr offer

theorem stableFrame (f : frame x s) (stable : StableWords s u) (base : u.getReg .x2 = 0x18d0) :
    frame x u ∧ slots u = slots s ∧ pad u = pad s := by
  refine ⟨LogCap.OwnerFrame.move f (fun q hq => stable.region q hq.owner) base,
    congrArg BitVec.toNat stable.quiet.number,congrArg BitVec.toNat stable.pad⟩

#print axioms Turn.prepend
#print axioms stableFrame
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
