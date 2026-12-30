import ReaderInstalledFirstPaid2752
import R9aOrders2752

/-! See ReaderInstalledProducer2752 §48. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (Stages)
open Uniform2752.Asked (projected restrict_all)
open SignerLog.Reader.Replay (Passed WinningOrder)
open InstalledRows (mask)
open LostBound (eval_eq_of_qall)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
    {a : BitVec 256} {sa : Salt}

theorem firstHash_mask :
    mask p (firstHash sk m h a) = mask p h := by
  funext q
  unfold mask projected
  split
  next ok => exact firstHash_off ok.1
  next => rfl

theorem firstHash_launch :
    evalWithAnswerFn (firstHash sk m h a) (launch sk m) =
      evalWithAnswerFn h (launch sk m) :=
  eval_eq_of_qall common _ (restrict_all common (startup sk m))
    (fun _ ok => firstHash_off ok.1)

theorem firstHash_upper (r : Salt) (b : BitVec 256) :
    (S sk m r b).r3 (firstHash sk m h a) p = (S sk m r b).r3 h p ∧
    (S sk m r b).r2 (firstHash sk m h a) p = (S sk m r b).r2 h p ∧
    (S sk m r b).r1 (firstHash sk m h a) p = (S sk m r b).r1 h p := by
  have top : (S sk m r b).r3 (firstHash sk m h a) p = (S sk m r b).r3 h p :=
    eval_eq_of_qall _ _ (stage3 sk m r b p) (fun _ ok => firstHash_off ok.1)
  have mid : (S sk m r b).r2 (firstHash sk m h a) p = (S sk m r b).r2 h p := by
    unfold Stages.r2
    rw [top]
    exact eval_eq_of_qall _ _ (stage2 sk m r b p _) (fun _ ok => firstHash_off ok.1)
  refine ⟨top,mid,?_⟩
  unfold Stages.r1
  rw [mid]
  exact eval_eq_of_qall _ _ (stage1 sk m r b p _) (fun _ ok => firstHash_off ok.1)

theorem firstHash_passed :
    Passed (S sk m 0 0) (firstHash sk m h a) p ↔ Passed (S sk m 0 0) h p := by
  obtain ⟨top,mid,low⟩ := firstHash_upper (sk := sk) (m := m) (h := h) (a := a) (p := p) 0 0
  unfold Passed
  rw [top,mid,low]

theorem firstHash_order :
    WinningOrder sk m (firstHash sk m h a) p sa a ↔ WinningOrder sk m h p sa a := by
  have low := (firstHash_upper (sk := sk) (m := m) (h := h) (a := a) (p := p) sa a).2.2
  unfold WinningOrder
  rw [firstHash_mask,firstHash_launch,low]

#print axioms firstHash_mask
#print axioms firstHash_launch
#print axioms firstHash_upper
#print axioms firstHash_passed
#print axioms firstHash_order
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
