import ReaderMenuRoot2752
import ReaderOwnerWitness2752
import SignLogRetainedOwnerResidue2752
import SignLogRetainedWrites2752

/-! See ReaderMenuRoot2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.OwnerTip (w read small)
open Signer.MenuChain (load)
open Attached.Route (height)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt rowsExist)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {s t z : MachineState} {A c : ℕ → ℕ}
  {x : Paid} {L : Finset (Cache.Slot h)} {f b n : ℕ}

namespace Cache

theorem RootQuery.cells (q : RootQuery L t z s f b n)
    (owner : (Alias29.U2752.Signer.OwnerMenu.args t f b n).owner.toNat = x.rowIndex)
    (ptr : ∀ u, halvesAt x s u = Stores.Cached.ptr (Alias29.U2752.Signer.OwnerMenu.args t f b n) t (bitIndex u).val) :
    HalfCells L x.rowIndex (halvesAt x s) ∧
    ∀ u, tipNode s (halvesAt x s u) =
      tipNode z (Stores.Cached.ptr (Alias29.U2752.Signer.OwnerMenu.args t f b n) t (bitIndex u).val) := by
  constructor
  · intro u
    obtain ⟨o,k,own,mem,p,_⟩ := q.live (bitIndex u)
    exact ⟨o,k,own.trans owner,mem,(ptr u).trans p⟩
  · intro u
    obtain ⟨o,k,_,_,p,eq⟩ := q.live (bitIndex u)
    rw [ptr u,p]
    exact congrArg nodeOf eq.symm

#print axioms RootQuery.cells
end Cache

namespace Live
open Cache (selectedPtr halvesAt childrenAt bitIndex tipNode rootPacket)
variable {entry call ringState out : MachineState}

theorem OwnerView.rootChildren (view : OwnerView x A c L s) (eq : h = height x.p) :
    (halvesAt x s false,halvesAt x s true) = Lower.children s (selectedPtr x s) := by
  obtain ⟨k,lt,ptr⟩ := (view.atPair eq (Nat.zero_le _)).selected (Nat.zero_le _)
  obtain ⟨lo,hi,_⟩ := paidRange x (Nat.zero_le _)
  rw [← eq] at hi
  obtain ⟨al,_,_,bound⟩ := view.lane.layout.span (by omega) hi lt
  exact childrenAt ptr al bound

theorem OwnerView.rowsStart (view : OwnerView x A c L s) (eq : h = height x.p)
    (r : Retained x entry call ringState s out) :
    ∃ U M : Table, ∃ rows : Rows x.h r.a r.wire U M,
      PathMerge.parent (x.h (Verifier.OwnerRoot.request
        (payloadAt r.a (rowPair r.a U M 0) (rowFit (r := r) rows)))) = r.nodes 0 0 := by
  obtain ⟨a,hist,ordinary,d₀,w₀,y,u,z₀,v,front⟩ := view.origins.history
  obtain ⟨t,Z,_,_,B,N,_,field,offer,_,_,_,kids,parent,_,_,_,q⟩ := view.tipSite eq
  let F := Stores.Owner.Heap.baseAt (h.count+x.rowIndex)
  let g := Alias29.U2752.Signer.OwnerMenu.args t F B N
  have name : g.owner = w x.rowIndex := by
    change w (read t (Stores.Owner.Heap.baseAt (h.count+x.rowIndex)+40)) = _
    rw [field,Nat.add_sub_cancel_left]
  have site : x.rowIndex = (Verifier.OwnerRoot.site r.a).val :=
    (ordinary.read r front hist.copy).2.2.1
  have own : g.owner.toNat = x.rowIndex := by
    rw [name]
    exact small (by have := (Verifier.OwnerRoot.site r.a).isLt; omega)
  have pair := (view.rootChildren eq).trans kids
  have ptr : ∀ j, halvesAt x s j = Stores.Cached.ptr g t (bitIndex j).val := by
    intro j
    cases j
    · exact congrArg Prod.fst pair
    · exact congrArg Prod.snd pair
  obtain ⟨cells,loads⟩ := q.cells (x := x) own ptr
  obtain ⟨U,M,rows⟩ := rowsExist x.h r.a r.wire
  refine ⟨U,M,rows,?_⟩
  have labels : rowPair r.a U M 0 =
      (tipNode Z (Stores.Cached.ptr g t 0),tipNode Z (Stores.Cached.ptr g t 1)) := by
    rw [← rows.labels,hist.labels ordinary front r cells,loads false,loads true]
    <;> rfl
  have pos : Z.getMem 4320 = BitVec.ofNat 64 (Verifier.OwnerRoot.location r.a).val := by
    rw [q.pos,← ownerLocation r,← offer.pos,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have addr : g.owner = BitVec.ofNat 64 (Verifier.OwnerRoot.site r.a).val := by
    rw [name,site] <;> rfl
  have packet := rootPacket (a := r.a) (g := g) pos addr labels (rowFit (r := r) rows)
  rw [← packet]
  exact parent.symm

#print axioms OwnerView.rootChildren
#print axioms OwnerView.rowsStart
end Live
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
