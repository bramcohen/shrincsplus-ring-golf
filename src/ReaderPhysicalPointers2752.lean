import SignLogA5ColdMenu2752
import ReaderPhysicalAgreement2752
import SignLogRetainedOwnerIndex2752

/-! ReaderPhysicalPointers2752.md. All paths start at the same retained pair. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (baseAt)
open Signer.OwnerTip (w read small)
open PathWire (profile observed)
open Attached.Route (height)
open Uniform2752.Digest (Place)
open Cache (Slot halfSlot addrOf)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {s : MachineState} {A c : ℕ → ℕ}
  {x : Paid} {L : Finset (Slot h)} {K : Fin 4} {R m : ℕ}

def PairAt (K : Fin 4) (R : ℕ) (A c : ℕ → ℕ) (s : MachineState) (m : ℕ) : Prop :=
  let ps := observed K R s
  At A c (2*ownerIndex K R (m+1)) (ps m).1 ∧
    At A c (2*ownerIndex K R (m+1)+1) (ps m).2

theorem PairAt.choose (pair : PairAt K R A c s m)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    At A c (ownerIndex K R m) (OwnerPath.chosen R m (observed K R s)) := by
  have bit := ownerBit lt le
  rw [OwnerPath.chosen,ownerStep K R le]
  split
  · rename_i yes
    rw [bit.mp yes,Nat.add_zero]
    exact pair.1
  · rename_i no
    have ne := mt bit.mpr no
    rw [show R / 2^m % 2 = 1 by omega]
    exact pair.2

theorem OwnerView.allPairs (view : OwnerView x A c L s)
    (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    PairAt K R A c s m := by
  let D := OwnerPath.top (PathWire.owner K)
  suffices walk : ∀ n j : ℕ, j+n = D → PairAt K R A c s j from
    walk (D-m) m (by unfold D; omega)
  intro n
  induction n with
  | zero =>
    intro j e
    have same : j = OwnerPath.top (PathWire.owner K) := e
    have root : ownerIndex K R (OwnerPath.top (PathWire.owner K)+1) = 1 := by
      rw [ownerIndex,Nat.sub_self,Nat.div_eq_of_lt lt] <;> rfl
    rw [same]
    dsimp only [PairAt]
    rw [root,PathWire.observed_top]
    exact ⟨view.first,view.second⟩
  | succ n ih =>
    intro j e
    have le' : j+1 ≤ OwnerPath.top (PathWire.owner K) := by unfold D at e; omega
    have prev := (ih (j+1) (by omega)).choose lt le'
    obtain ⟨lo,_,hi⟩ := ownerRange lt le'
    have pair := prev.pair view.lane (by omega) (by rw [← size]; exact hi (by omega))
    rw [PathWire.observed_next (by omega : j < OwnerPath.top (PathWire.owner K))] at pair
    exact pair

def ownerHalf (p : Place) (s : MachineState) (R : ℕ) (i : Fin 2) :=
  let ptr := OwnerPath.chosen R 0 (observed (profile p) R s)
  let pair := Lower.children s ptr
  if i.val = 0 then pair.1 else pair.2

theorem OwnerView.halfRecord (view : OwnerView x A c L s)
    (size : (height x.p).count = h.count) (o : Fin h.count) (i : Fin 2) :
    ∃ k : Fin 25, halfSlot o i k ∈ L ∧
      ownerHalf x.p s o.val i = addrOf (halfSlot o i k) ∧
      ∃ n < tipLimit h, k.val = (s.getByte (w (0xffb400+(2*n+i.val)))).toNat := by
  have count : (routeHeight (profile x.p)).count = h.count := by
    rw [routeHeight_eq,size]
  have pow := (routeFacts (profile x.p)).2.1.symm.trans count
  have lt := o.isLt
  rw [← pow] at lt
  have atTip := (view.allPairs count lt (Nat.zero_le _)).choose lt (Nat.zero_le _)
  rw [ownerIndex,Nat.sub_zero,pow_zero,Nat.div_one,pow] at atTip
  obtain ⟨t,_,_,_,B,N,entry,field,_,_,_,_,kids,_,_,bound,high,query⟩ :=
    view.origins.boundedTipRead (j := h.count+o.val) view.lane.layout (by omega) (by omega) atTip
  let F := baseAt (h.count+o.val)
  let g := _root_.Alias29.U2752.Signer.OwnerMenu.args t F B N
  have name : g.owner = w o.val := by
    change w (read t (baseAt (h.count+o.val)+40)) = _
    rw [field,Nat.add_sub_cancel_left]
  have own : g.owner.toNat = o.val := by
    rw [name]
    exact small (by have := Stores.Owner.Heap.width h; omega)
  obtain ⟨u,k,hu,mem,ptr,_⟩ := query.live i
  have eq : u = o := Fin.ext (hu.trans own)
  subst u
  have valid : Stores.Cached.Valid g := entry.valid
  have ix : k.val = (t.getByte (g.table i.val)).toNat := by
    have atCell := congrArg BitVec.toNat ptr
    change (Stores.Cached.ptr g t i.val).toNat = _ at atCell
    rw [Stores.Cached.ptr,valid.half_nat i.isLt,own,Cache.address] at atCell
    simp only [halfSlot] at atCell
    omega
  have address : g.table i.val = w (0xffb400+(2*N+i.val)) := by
    have hn := entry.count
    have off : g.off.toNat = 32*N := small (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [valid.table_nat i.isLt,off,small (by omega)]
    omega
  have ix' : k.val = (s.getByte (w (0xffb400+(2*N+i.val)))).toNat := by
    rw [← address,(commonHalf high valid i.isLt).1]
    exact ix
  refine ⟨k,mem,?_,N,bound,ix'⟩
  dsimp only [ownerHalf]
  rw [kids]
  by_cases e : i.val = 0
  · rw [if_pos e]
    rw [e] at ptr
    exact ptr
  · rw [if_neg e]
    have one : i.val = 1 := by omega
    have ptr' : Stores.Cached.ptr g t 1 = addrOf (halfSlot o i k) := by
      rw [← one]
      exact ptr
    exact ptr'

theorem OwnerView.halfPointer (view : OwnerView x A c L s)
    (size : (height x.p).count = h.count) (o : Fin h.count) (i : Fin 2) :
    ∃ k : Fin 25, halfSlot o i k ∈ L ∧
      ownerHalf x.p s o.val i = addrOf (halfSlot o i k) := by
  obtain ⟨k,mem,ptr,_⟩ := view.halfRecord size o i
  exact ⟨k,mem,ptr⟩

#print axioms OwnerView.halfRecord
#print axioms PairAt.choose
#print axioms OwnerView.allPairs
#print axioms OwnerView.halfPointer
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
