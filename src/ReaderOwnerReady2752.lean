import ReaderOwnerRaw2752
import ReaderOwnerSeek2752
import ReaderOwnerLayout2752
import SignLogCapChildNormOwner2752

/-! The common physical seek and model readback. See R3oOwner2752 §§2–3
and ReaderOwnerLayer2752.md. -/
-- SignLogOwnerActiveLabels2752.md
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached.Route (height)
open Alias29.U2752.Signer.OwnerMenu (Choices)
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerStart SearchStart)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (FixedBoot)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (emptyChoices)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.InstalledRows (response)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {Q : Type} {p : Place} {f : Hash} {v t : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {sa : Salt} {mark : Mark} {a : BitVec 256}
    {input : ShrincsGolf.Input legacy2752.sizes .sign} {c : Fin (newCT 0)}

theorem choicesOfEmpty (zero : emptyChoices t) : Choices t :=
  fun i j => zero.bound i.val i.isLt j.val j.isLt

def SeekLoads (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place)
    (c : Fin (newCT 0)) (f : Hash) (L : Inputs) : Prop :=
  ∀ t n, SearchStart (height p) ((ownerStart v sa a p c.val).setPC 0x69cc) t →
    Prefix Alias29.U2752.SignerLog.image f ownerStop (ownerStart v sa a p c.val) t n →
    n ≤ 33688580 → LoadsAt t L

theorem readyOfLoads (boot : FixedBoot input v) (pick : Uniform2752.Digest.pick mark a = some p)
    (load : SeekLoads v sa a p c f L) (read : ReadsAtoms p f (z ∘ e))
    (good : ((fixedModel (height p) L e).rootOf z).Good 0)
    (ok : ¬ (fixedModel (height p) L e).ovfOf z) :
    Prepared f c (response p f) (((fixedModel (height p) L e).rootOf z).order 0)
      (ownerStart v sa a p c.val) := by
  obtain ⟨init,_,_⟩ := boot.primed sa c.val pick
  obtain ⟨u,n,seek,inst,ring,empty,high,pre,cost⟩ := boot.seek f sa c.val pick
  have fields := (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normControl (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normTable boot.table sa a p c.val)
    (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normFields v sa c.val pick) seek).2
  have access : Access p f u L e z (height p) :=
    ⟨read,fields.pos,(fun o _ => load u n seek pre cost o),⟨input,high⟩⟩
  obtain ⟨A,eq,yes,no⟩ := access.root good ok
  rw [← eq]
  exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normalizedPrepared (veto := c) boot.table pick init seek inst A yes no
    (choicesOfEmpty empty) (ring _) pre (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normReserve _ cost)

#print axioms choicesOfEmpty
#print axioms readyOfLoads
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
