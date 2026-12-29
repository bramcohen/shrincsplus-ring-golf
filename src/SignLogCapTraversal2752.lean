import SignLogCapStream2752
import SignLogCapBucket2752
import SignLogCapMeeting2752
import SignLogCapOwnerHeap2752

/-! See docs/reduction/SignLogCapTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent Again)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (digit upperDigits payload)
open Uniform2752.GiveUp.LogRows.Orders (Index Root pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.Stream (Model Rounds Complete)
open TargetStages (rowIndex basePlace)
open TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (AtPair Heap Handle Prepared slots pad)
open Stores.OwnerOffer (Tree)
open Alias29.Shortage (Ans)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {p : Place} {h : Hash} {r : Root} {s : MachineState}

def answer (h : Hash) (p : Place) (i : Fin 4) (x : Index) : Ans :=
  h (OfferClass.packet i.val (digit p i) (upperDigits p i) (payload x))

def LivePair (s : MachineState) (i : Index) :=
  ∃ x : RowLabel × RowLabel, pack x = i ∧ Limbs s x

def lowerModel (h : Hash) (p : Place) (l : Layer) (c : Fin (newCT (parent l).idx)) :
    Model MachineState MachineState where
  emit s x u := Offers.Arrives h l s u ∧ u.pc = (parent l).base ∧
    ¬ Stores.UpperOffer.Callback.Veto u ∧ (u.getMem 0x18f0).toNat = c.val ∧
    FieldsAt u (basePlace p l) ∧ LivePair u x
  resume := Again h l

theorem lower_visits {c : Fin (newCT (parent l).idx)} :
    Offers.Visits h l c (answer h p (rowIndex l)) (Complete (lowerModel h p l c)) := by
  intro s x xs init _
  obtain ⟨u,⟨path,pc,clear,carry,fields,⟨pair,rfl,words⟩⟩,next⟩ := init.head
  refine ⟨u,path,pc,clear,carry,?_,next⟩
  exact congrArg h (lower fields words)

theorem lower_order {c : Fin (newCT (parent l).idx)}
    (cost : Offers.FirstAfter h (basePlace p l) l s)
    (body : ∀ u v, LowerFrames.Leaf l (Attached.resultPC l) s u → Leaf.Built l h u v →
      ∀ w, LogHeap.First l v w → ∃ A,
        Rounds (lowerModel h p l c) r (rowIndex l) A ∧ A 0 w) :
    Offers.OrderedAfter h (basePlace p l) l c (answer h p (rowIndex l)) (r.order (rowIndex l)) s := by
  apply cost.ordered
  intro u v lead built w first
  obtain ⟨A,rounds,start⟩ := body u v lead built w first
  exact ⟨_,lower_visits,rounds.complete start⟩

def ownerModel (h : Hash) (p : Place) (l : Tree) (c : Fin (newCT 0)) (J : MachineState → Prop) :
    Model (MachineState × ℕ) (MachineState × ℕ) where
  emit s x u := (∃ i, Prefix image h ownerStop s.1 u.1 i ∧ i + u.2 ≤ s.2) ∧
    pad u.1 = pad s.1 ∧ slots u.1 = slots s.1 ∧ (u.1.getMem 0x18f0).toNat = c.val ∧
    AtPair l u.1 ∧ J u.1 ∧ FieldsAt u.1 p ∧ LivePair u.1 x
  resume u t := Stores.OwnerOffer.Callback.Done l u.1 t.1 (h (Stores.OwnerOffer.query u.1)) ∧
    Stores.OwnerOffer.Callback.Resume l u.1 t.1 ∧ t.2 = u.2

theorem owner_heap {tree : Tree} {c : Fin (newCT 0)} {J : MachineState → Prop} :
    Heap h tree c (answer h p 0)
      (fun s b => Complete (ownerModel h p tree c J) (s,b)) J := by
  intro s b x xs init _ _
  obtain ⟨⟨u,left⟩,⟨⟨j,path,small⟩,eq,credit,carry,atPair,extra,fields,⟨pair,rfl,words⟩⟩,next⟩ :=
    Complete.head init
  exact ⟨u,j,left,path,small,eq,credit,carry,congrArg h (owner fields words),atPair,extra,
    fun v done resume => next (v,left) ⟨done,resume,rfl⟩⟩

theorem owner_ready {tree : Tree} {c : Fin (newCT 0)} {J : MachineState → Prop}
    {A : ℕ → MachineState × ℕ → Prop} {start : MachineState} {n b : ℕ}
    (rounds : Rounds (ownerModel h p tree c J) r 0 A) (init : A 0 (s,b))
    (callback : Handle h tree J) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (credit : 1150000 ≤ slots s) (work : n+b ≤ 700000000) :
    Prepared h c (answer h p 0) (r.order 0) start := by
  have size : (r.order 0).length ≤ 1150000 := by
    rw [Root.order,List.length_take]
    exact Nat.min_le_left _ _
  exact (owner_heap (p := p)).prepare callback (rounds.complete init) pre zero
    (size.trans credit) work size

end
end Alias29.U2752.SignerLog.Scan.OfferWire
