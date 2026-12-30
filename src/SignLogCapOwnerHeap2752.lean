import SignLogOwnerTraversal2752
import SignOwnerOfferRun

/-! See docs/reduction/SignLogCapOwnerHeap2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree Pair regs count query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Veto Done Resume)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

structure AtPair (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = l.base
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = l.link
  base : s.getReg .x2 = 0x18d0
  more : count s ≠ 0
  valid : Pair (regs s)
  table : Signer.OfferZero.Table s
  clear : ¬ Veto s

def Handle (h : Hash) (l : Tree) (J : MachineState → Prop) : Prop :=
  ∀ u, J u → AtPair l u → ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) → t.getReg .x10 = 1 → Typed t

variable {ι : Type} {h : Hash} {l : Tree} {c : Fin (newCT 0)} {f : ι → Ans}
    {I : MachineState → ℕ → List ι → Prop} {J : MachineState → Prop} {xs : List ι}

def Heap (h : Hash) (l : Tree) (c : Fin (newCT 0)) (f : ι → Ans)
    (I : MachineState → ℕ → List ι → Prop) (J : MachineState → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) → pad s < 14 → Wins c f (x::xs) s → ∃ u i left, Prefix image h ownerStop s u i ∧
    i + left ≤ b ∧ pad u = pad s ∧ slots u = slots s ∧
    (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧ AtPair l u ∧ J u ∧
    ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) → Resume l u t → I t left xs

theorem Heap.ordered (walk : Heap h l c f I J) (callback : Handle h l J) :
    Ordered h l c f I := by
  apply Traversal.ordered
  intro s b x ys init small win
  obtain ⟨u,i,left,pre,lim,eq,credit,carry,answer,pair,extra,next⟩ := walk s b x ys init small win
  have ready : Ready l u :=
    ⟨pair.pc,pair.ctrl,pair.link,pair.base,pair.more,pair.valid,pair.table⟩
  exact ⟨u,i,left,pre,lim,eq,credit,ready,carry,answer,fun _ => pair.clear,
    fun t done => ⟨callback u extra pair t done,next t done⟩⟩

def Prepared (h : Hash) (c : Fin (newCT 0)) (f : ι → Ans) (xs : List ι)
    (start : MachineState) : Prop :=
  ∃ l I s n b, Ordered h l c f I ∧ I s b xs ∧ Prefix image h ownerStop start s n ∧
    pad s = 0 ∧ xs.length ≤ slots s ∧ n+b+12265*xs.length+84845 ≤ CYCLE_LIMIT

theorem Heap.prepare {start s : MachineState} {n b : ℕ}
    (walk : Heap h l c f I J) (callback : Handle h l J)
    (init : I s b xs) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (size : xs.length ≤ slots s)
    (work : n+b ≤ 700000000) (credit : xs.length ≤ 1150000) :
    Prepared h c f xs start :=
  ⟨l,I,s,n,b,walk.ordered callback,init,pre,zero,size,first_pass_room work credit⟩

end Alias29.U2752.LogCap.OwnerPass
