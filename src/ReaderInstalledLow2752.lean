import ReaderInstalledReached2752
import SignLogRingReadCopy2752
import VerifierRootWordBounds

/-! See ReaderInstalledProducer2752 §33. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.PackValue (triple addr)
open Uniform2752.Digest (Accepted)
open RingRows.Twin (cellSlot slot_source cell atWord)
open Attached.Route (FixedHead)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {A : Accepted} {V : Nodes} {d : ℕ} {t v a b : MachineState}

def lowNumber (A : Accepted) (V : Nodes) (i : ℕ) :=
  if i = 1 then RootWords.amount (V 45 (active A 45) (Forward.value A 46+13))
  else RootWords.amount (V (i-2) (other A (i-2)) (Forward.value A (i-2)))

theorem tripleAmount (v : MachineState) (i : ℕ) :
    (triple v.mem i).toNat = RootWords.amount (ordinaryNode v (addr i)) := by
  rw [← fromWords]
  have bound := (triple v.mem i).isLt
  simp only [RootWords.amount,Unpack.node,BitVec.toNat_ofNat]
  omega

theorem Reached.low (done : Reached A V 0 t) (out : Row2.Output t v d)
    (kept : KeptCopy v a) (fixed : FixedHead a b)
    (i : ℕ) (hi : i = 1 ∨ 4 ≤ i ∧ i < 48) :
    (triple b.mem i).toNat = lowNumber A V i := by
  rw [fixed i (by omega) (by omega) (by omega),kept.inputs.triple i (by omega),tripleAmount]
  rcases hi with rfl|range
  · have eq : ordinaryNode v (addr 1) = atWord t (cell 0) := copyWords out.field
    rw [eq,done.guard (by decide),lowNumber,if_pos rfl]
  · have pos : addr i = Row2.dst .siblings (i-2-2) := by
      rw [addr,Row2.dst,Row2.word]
      congr 1
      omega
    have eq := copyWords (out.sibling (i-2-2) (by omega))
    rw [slot_source,show i-2-2+2 = i-2 by omega,← cellSlot] at eq
    rw [pos,eq,done.marks (i-2) (by omega) (by omega),lowNumber,if_neg (by omega)]

#print axioms tripleAmount
#print axioms Reached.low
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead
