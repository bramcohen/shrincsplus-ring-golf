import ReaderOwnerClear2752

/-! Select one normalized machine start per place and carry. See ReaderOwnerClear2752.md. -/
-- SignLogOwnerActiveLabels2752.md
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Attached.Route (height OwnerInputs)
open RingRows.LogCharge (AtClear)
open Retry.A5 (emptyChoices)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom ReadsAtoms)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open Alias29.Shortage (Ans)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.InstalledRows (response)
open scoped Classical

variable {Q : Type} {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {v x : MachineState} {p : Place} {c : Fin (newCT 0)} {a : BitVec 256}
    {e : Atom ↪ Q} {z : Q → Ans} {f : Hash}

/-- Both synthetic inputs are independent of all responses on the owner row. -/
structure Starts (input : ShrincsGolf.Input legacy2752.sizes .sign) where
  base : MachineState
  boot : FixedBoot input base
  digest : Place → BitVec 256
  pick : ∀ p, Uniform2752.Digest.pick (fun _ => 0) (digest p) = some p
  raw : Place → Fin (newCT 0) → MachineState
  cut : ∀ p (c : Fin (newCT 0)), Synthetic input base 0 (digest p) p c.val (raw p c)

def starts (input : ShrincsGolf.Input legacy2752.sizes .sign) : Starts input := by
  let v := Classical.choose (fixedBoot input)
  have boot : FixedBoot input v := Classical.choose_spec (fixedBoot input)
  let a := fun p => Classical.choose (dummyPick p)
  have pick : ∀ p, Uniform2752.Digest.pick (fun _ => 0) (a p) = some p :=
    fun p => Classical.choose_spec (dummyPick p)
  exact ⟨v,boot,a,pick,fun p c => Classical.choose (boot.clear 0 c.val (pick p)),
    fun p c => Classical.choose_spec (boot.clear 0 c.val (pick p))⟩

def Starts.start (S : Starts input) (p : Place) (c : Fin (newCT 0)) := wipe (S.raw p c)

theorem Starts.ready (S : Starts input) (c : Fin (newCT 0)) (read : ReadsAtoms p f (z ∘ e))
    (good : ((fixedModel (height p) zeroInputs e).rootOf z).Good 0)
    (ok : ¬ (fixedModel (height p) zeroInputs e).ovfOf z) :
    Alias29.U2752.LogCap.OwnerPass.Prepared f c (response p f) (((fixedModel (height p) zeroInputs e).rootOf z).order 0)
      (S.start p c) := by
  have init := (S.boot.primed 0 c.val (S.pick p)).1
  obtain ⟨t,n,seek,inst,ring,empty,high,loads,pre,bound⟩ := (S.cut p c).seek init f
  have table := Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normTable S.boot.table 0 (S.digest p) p c.val
  have fields := Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normFields S.base 0 c.val (S.pick p)
  have access : Access p f t zeroInputs e z (height p) :=
    ⟨read,(Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normControl table fields seek).2.pos,(fun o _ => loads o),⟨input,high⟩⟩
  obtain ⟨A,eq,yes,no⟩ := access.root good ok
  have carry : (t.getMem 0x18f0).toNat = c.val := by
    rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.installedTarget S.base 0 (S.digest p) p c.val (c.isLt.trans (by decide))
  rw [← eq]
  exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normPrepared (veto := c) table fields seek inst A.rowModel A.root yes
    A.left A.right (choicesOfEmpty empty) carry (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.primedContext init seek (ring _))
    (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.DebitReadback.credit inst).ge no pre (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.normReserve _ (by omega))

#print axioms starts
#print axioms Starts.ready
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
end
