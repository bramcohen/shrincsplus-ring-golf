import R9aPresence2752

/-! See R9aTraversal2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Tickets (BothSeeks Openable)
open Alias29.Images.FieldTree (Node)

open PathWire (profile ownerRow observed Linked MenuLinks Siblings)
open OwnerCodec (tip)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open Issue.Opening (Typed)
open Live (Lane Starts Values Book)
open OwnerPath (top)
open Cache (Slot)
open Stores.Owner (Height)

def readsAt (p : Place) (a : BitVec 256) (s : MachineState) : Prop :=
  let k := profile p
  let r := ownerRow a k
  let ps := observed k r s
  Linked k r s ∧ MenuLinks (tip r ps s) ∧ Siblings k r ps s ∧ menuBounds (tip r ps s)

variable {p : Place} {a : BitVec 256} {sa : Salt} {s t u w : MachineState}
  {h : Height} {L : Finset (Slot h)} {A c : ℕ → ℕ} {x : Duo}

theorem readLane (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner (profile p))+1)) (a : BitVec 256) :
    readsAt p a s := by
  let r := ownerRow a (profile p)
  obtain ⟨menu,bounds⟩ := lane.menu start size r
  exact ⟨lane.links start size r,menu,lane.small start size r,bounds⟩

theorem heightCount (p : Place) :
    (height p).count = 2^(OwnerPath.top (PathWire.owner (profile p))+1) := by
  unfold height PathWire.owner profile Stores.profileNumber
  by_cases a : p.2.1.val < 960 <;> by_cases b : p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem readAcross (book : Book A c L s t) (fit : Values h A c s) (eq : h = height x.p)
    (roots : Roots h c s t) (start : Starts A c s) :
    readsAt x.p x.a s ∧ readsAt x.p x.b t := by
  have size : h.count = 2^(OwnerPath.top (PathWire.owner (profile x.p))+1) := by rw [eq,heightCount]
  have right : Starts A c t := by rw [Starts,roots.left,roots.right]; exact start
  obtain ⟨l,r⟩ := book.lanes fit
  exact ⟨readLane l start size x.a,readLane r right size x.b⟩

theorem typedOne (ready : Openable p a sa s) (path : readsAt p a s)
    (f : Hash) (pair : Pair (regs s))
    (done : Done (OwnerFinish.tree (PathWire.owner (profile p))) s t (f (query s)))
    (yes : t.getReg .x10 = 1) : Typed t := by
  obtain ⟨links,menu,small,bounds⟩ := path
  exact ready.ready.typed (hash := f) pair links menu small ready.fields
    (bounds.opening ready.bank) done yes

#print axioms readsAt

#print axioms readLane
#print axioms heightCount
#print axioms readAcross
#print axioms typedOne
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
