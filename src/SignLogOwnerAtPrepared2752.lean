import SignLogInstalledOwner2752
import SignLogCapOwnerHeap2752

/-! The fixed owner model needs only worker 8's `Prepared` of the owner order.
Statement and proofs; built by the lead before landing. -/
noncomputable section
namespace Alias29.U2752.InstalledRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.Images.FieldTree (Node)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.CountScreen (newCT)
open LogRows (Header digit upperDigits drawSplit header)
open LogRows.Orders
open LogRows.Orders.OwnerModel (Inputs number Atom)
open SignerLog.Scan.TargetStages (S visit ownerStart launch)
open Uniform2752.Digest (Place)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- Worker 8's `Prepared` of the owner order, for the installed model at a fixed
width, load and carry, at every row reply with a good root and no overflow. -/
def OwnerPrepared {D : Finset Query} {p : Place}
    (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256) (u : D → Ans)
    (w : ℕ) (hw : w = 16 ∨ w = 32 ∨ w = 64) (load : Inputs) (c : Fin (newCT 0)) : Prop :=
  let tree := OwnerModel.model w ((number hw load).trans (Atom.cell hdr one))
  ∀ v : LogRows.R D 0 p → Ans,
    let z := ((drawSplit hdr.draw).equiv v).1
    let g := raw (i := 0) (p := p) u v
    let f := mask p g
    (tree.rootOf z).Good 0 → ¬ tree.ovfOf z →
    LogCap.OwnerPass.Prepared f c (response p f) ((tree.rootOf z).order 0)
      (ownerStart (evalWithAnswerFn g (launch sk m)) sa a p
        ((S sk m sa a).r1 (extend D ∅ u) p).2.2)

theorem OwnerPrepared.ownerAt {D : Finset Query} {p : Place}
    {hdr : Header D 0 p (digit p 0) (upperDigits p 0)}
    {one : ∀ q : Query, q.1 = 0 → q ∈ D}
    {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256} {u : D → Ans}
    {w : ℕ} {hw : w = 16 ∨ w = 32 ∨ w = 64} {load : Inputs} {c : Fin (newCT 0)}
    (ready : OwnerPrepared hdr one sk m sa a u w hw load c) :
    OwnerAt hdr one sk m sa a u :=
  ⟨w,hw,load,c,ready⟩

theorem OwnerPrepared.works {D : Finset Query} {p : Place}
    {hdr : Header D 0 p (digit p 0) (upperDigits p 0)}
    {one : ∀ q : Query, q.1 = 0 → q ∈ D}
    {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256} {u : D → Ans}
    {w : ℕ} {hw : w = 16 ∨ w = 32 ∨ w = 64} {load : Inputs} {c : Fin (newCT 0)}
    (ready : OwnerPrepared hdr one sk m sa a u w hw load c) :
    Works hdr u (S sk m sa a) :=
  ready.ownerAt.works

#print axioms OwnerPrepared.ownerAt
#print axioms OwnerPrepared.works

/-- The owner rows of the upper assembly, from `OwnerPrepared` at some fixed width, load and
carry for each reached owner row. The conclusion is `InstalledRows.OwnerRows sk m` unfolded. -/
theorem ownerRows_of_prepared (sk : SecretKey) (m : Message)
    (prepared : ∀ (D : Finset Query), LogCapTail.Covers D →
      ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D) (u : D → Ans) (pair : Node × Node),
      evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
      ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
      Digest.pick (Signer.TopTokens.mark pair) a = some p →
      LogRows.Reached 0 p (S sk m sa a) (extend D ∅ u) →
      ∃ (w : ℕ) (hw : w = 16 ∨ w = 32 ∨ w = 64) (load : Inputs) (c : Fin (newCT 0)),
        OwnerPrepared (header (p := p) (i := 0) (fun _ => one _ rfl)) one sk m sa a u w hw load c) :
    ∀ (D : Finset Query), LogCapTail.Covers D →
      ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D) (u : D → Ans) (pair : Node × Node),
      evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
      ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
      Digest.pick (Signer.TopTokens.mark pair) a = some p →
      (LogRows.Reached 0 p (S sk m sa a) (extend D ∅ u) →
        OwnerAt (header (p := p) (i := 0) (fun _ => one _ rfl)) one sk m sa a u) := by
  intro D cover one u pair top sa a p pick reach
  obtain ⟨w,hw,load,c,ready⟩ := prepared D cover one u pair top sa a p pick reach
  exact ready.ownerAt

#print axioms ownerRows_of_prepared
end Alias29.U2752.InstalledRows
end
