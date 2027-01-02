import SignLogCapProjection2752
import SignLogCapLand2752

/-! See docs/reduction/SignLogCapMachine2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (Header drawSplit oracleAt payload offers)
open Uniform2752.GiveUp.LogRows.Orders (Root CapEvents CapLocal)
open Offers (Prepared credit)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {D : Finset Query} {s : MachineState} {l : Layer} {p : Place}
    {sk : SecretKey} {m : Message} {ref : Hash} {sa : Salt} {a : BitVec 256}
    {n b c : ℕ} {u : D → Ans} {tape : Fin (2^25) → Ans}

theorem fits_credit (r : Root) (l : Layer) :
    (r.order (rowIndex l)).length ≤ credit l := by
  have eq : offers (rowIndex l).val = credit l := by cases l <;> decide +kernel
  rw [Root.order,List.length_take,← eq]
  exact Nat.min_le_left _ _

def LowerMachine (hdr : Header D (rowIndex l) p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (sk : SecretKey) (m : Message)
    (sa : Salt) (a : BitVec 256) (ref : Hash) : Prop :=
  let Z := (drawSplit hdr.draw).N → Ans
  ∃ (carry : Z → Fin (newCT (rowIndex l).val)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents (rowIndex l) root ovf ∧
    ∀ v : Uniform2752.GiveUp.LogRows.R D (rowIndex l).val p → Ans,
      let z := ((drawSplit hdr.draw).equiv v).1
      let g := oracleAt s n u tape v
      let f := rowHash p l g
      (root z).Good (rowIndex l) → ¬ ovf z →
      Offers.Prepared f (basePlace p l) l (carry z)
        (fun j => f (OfferClass.packet (rowIndex l).val b c (payload j)))
        ((root z).order (rowIndex l))
        (start (evalWithAnswerFn g (launch sk m)) (basePlace p l)
          (rowTarget sk m sa a ref p l) l)

theorem LowerMachine.local_order {hdr : Header D (rowIndex l) p b c}
    (machine : LowerMachine hdr s n u tape sk m sa a ref) :
    CapLocal hdr s n u tape (S sk m sa a) ref := by
  obtain ⟨carry,root,ovf,events,steps⟩ := machine
  refine ⟨carry,root,ovf,events,?_⟩
  refine fun v ok clear bad => ?_
  let g := oracleAt s n u tape v
  have eq : (fun j => g (OfferClass.packet (rowIndex l).val b c (payload j))) =
      (fun j => rowHash p l g (OfferClass.packet (rowIndex l).val b c (payload j))) :=
    funext fun j => (packet_projected hdr g (payload j)).symm
  unfold g at eq
  rw [eq]
  exact (steps v ok clear).failure (fits_credit _ l) (lower_miss l bad)

end
#print axioms fits_credit
#print axioms LowerMachine.local_order

end Alias29.U2752.SignerLog.Scan.TargetStages
