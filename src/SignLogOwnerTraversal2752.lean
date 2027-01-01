import SignLogOwnerIsolated2752
import SignLogOwnerOrdered2752
import SignLogOwnerReadCells2752

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Digest (Place)
open Attached.Route (OwnerInputs)
open Stores.OwnerOffer (Tree Pair regs query Outside)
open Stores.OwnerOffer.Callback (Done Resume Veto status Away)
open PathWire (owner profile ownerRow observed Siblings Linked MenuLinks)
open OwnerCodec (tip)
open SignerLog (image)
open SignerLog.Scan.TargetStages (Prepared RingFields)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure Context (p : Place) (a : BitVec 256) (sa : Salt) (s : MachineState) : Prop where
  prepared : SignerLog.Scan.TargetStages.Prepared p a sa s
  ring : RingFields (profile p) s

variable {ι : Type} {c : Fin (newCT 0)} {f : ι → Ans} {p : Place} {sa : Salt} {a : BitVec 256}
    {s t : MachineState} {h : Hash} {l : Tree} {I : MachineState → ℕ → List ι → Prop}

theorem Context.move (ctx : Context p a sa s) (keep : OwnerInputs s t) : Context p a sa t := by
  refine ⟨ctx.prepared.move keep,?_⟩
  intro i hi
  have same := OwnerFinish.fixed_triples (s := s) (t := t)
    (fun x hx => keep x (by omega)) i (by omega) (by omega) (by omega)
  rw [same]
  exact ctx.ring i hi

theorem Context.callback (ctx : Context p a sa s) {reply : BitVec 256}
    (done : Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t reply) : Context p a sa t := by
  apply ctx.move
  intro x hx
  apply done.frame
  · unfold Away Stores.OwnerOffer.Outside
    refine ⟨by omega,by omega,by omega,?_⟩
    rintro rfl
    exact absurd hx (by decide)
  · rintro rfl
    exact absurd hx (by decide)

abbrev caller (p : Place) := OwnerFinish.tree (owner (profile p))

def Selection (p : Place) (a : BitVec 256) (s : MachineState) :=
  let k := profile p
  let r := ownerRow a k
  let ps := observed k r s
  Linked k r s ∧ MenuLinks (tip r ps s) ∧ Siblings k r ps s ∧
    Attached.Route.HeadTrail.Opening (tip r ps s)

def Walks (h : Hash) (p : Place) (a : BitVec 256) (c : Fin (newCT 0)) (f : ι → Ans)
    (I : MachineState → ℕ → List ι → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) → pad s < 14 → Wins c f (x::xs) s →
    ∃ u i left, Prefix image h ownerStop s u i ∧ i + left ≤ b ∧ OwnerInputs s u ∧
    pad u = pad s ∧ slots u = slots s ∧ Ready (caller p) u ∧
    (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
    (status u (h (query u)) = 1 → ¬ Veto u ∧ Selection p a u) ∧
    ∀ t, Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done (caller p) u t (h (query u)) → Resume (caller p) u t → I t left xs

theorem Walks.ordered (walk : Walks h p a c f I) (sa : Salt) :
    Ordered h (caller p) c f (fun s b xs => I s b xs ∧ Context p a sa s) := by
  apply Traversal.ordered
  intro s b x xs init small win
  obtain ⟨u,i,left,pre,work,keep,eq,credit,ready,carry,answer,safe,next⟩ :=
    walk s b x xs init.1 small win
  have ctx := init.2.move keep
  refine ⟨u,i,left,pre,work,eq,credit,ready,carry,answer,fun yes => (safe yes).1,?_⟩
  intro t done
  refine ⟨?_,fun go => ⟨next t done go,ctx.callback done⟩⟩
  intro yes
  obtain ⟨links,menu,bound,data⟩ := (safe (done.selected_iff.mp yes).1).2
  exact ctx.prepared.typed ready.pair links menu bound ctx.ring data done yes

#print axioms Context.move
#print axioms Context.callback
#print axioms Walks.ordered
end Alias29.U2752.LogCap.OwnerPass
