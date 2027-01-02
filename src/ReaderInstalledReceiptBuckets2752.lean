import ReaderInstalledReceiptSelect2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §§41, 51. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Scan (scratch)
open TopSeek (field Write incWord)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure LinkedReceiptCallbacks (x : Paid) (d : Height) (c : ℕ → ℕ) (q : Word)
    (a b l r : MachineState) (ys : List Word) (B : ℕ) : Prop where
  hit : ∀ {s t u v i j p xs}, Reach x d c q l r ys s t (p::xs) →
    BucketState d c s t (p::xs) q → RootScan x.h x.p d c s t u v (p::xs) q →
    Held a b (atOffer d u) (atOffer d v) → answered x d u i → answered x d v j →
    i.getReg .x10 = 1 → j.getReg .x10 = 1 →
    OfferReads x (atOffer d u) ∧ OfferReads x (atOffer d v)
  empty : ∀ {s t u v i j}, Reach x d c q l r ys s t [] →
    BucketState d c s t [] q → RootScan x.h x.p d c s t u v [] q →
    Moved d c u v i j → Held a b i j →
    orderBudget x.h x.p x.caller (LinkedSelection x) i j (B+40*slots i+credit i) (B+40*slots i+credit j)
variable {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word} {s t u v : MachineState}
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Stores.Owner (Height)
open Stores.OwnerOffer (count)
open TopSeek (side)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
variable {x : Paid} {d : Height} {c : ℕ → ℕ} {q : Word}
  {a b l r e w z y : MachineState} {target B : ℕ} {ys : List Word}

theorem linkedReceiptLoop (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : LinkedReceiptCallbacks x d c q a b l r ys B) (room : 84845 ≤ B)
    (s t : MachineState) (xs : List Word) (reach : Reach x d c q l r ys s t xs)
    (held : Held a b s t) (st : BucketState d c s t xs q) :
    orderBudget x.h x.p x.caller (LinkedSelection x) s t (B+18+40*slots s+credit s) (B+18+40*slots s+credit t) := by
  induction xs generalizing s t with
  | nil =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    obtain ⟨i,j,step,moved⟩ := st.empty (x := x) scan
    have next := cont.empty reach st scan moved (step.held (scan.walk.held held))
    have same : slots i = slots s := by
      unfold slots
      rw [step.left.quiet.number,scan.walk.left.quiet.number]
    exact (scan.walk.prependOrder (step.prependOrder next)).weaken (by omega) (by omega)
  | cons p xs ih =>
    obtain ⟨u,v,scan⟩ := rootScan x.h x.p st.inv st.left.caller.scan st.right.caller.scan
      st.first st.second st.live
    have pass := st.right.row.paid.trans st.left.row.paid.symm
    have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
    obtain ⟨step,roots,left,right⟩ := scan.offer st.left.caller st.right.caller st.drawn
      pass bit st.source st.twins
    rw [tree] at left right
    have keep := step.held (scan.walk.held held)
    have num : count (atOffer d u) = count s :=
      step.left.quiet.number.trans scan.walk.left.quiet.number
    have more : count (atOffer d u) ≠ 0 := by rw [num]; exact st.more
    have eq : slots (atOffer d u) = slots s := congrArg BitVec.toNat num
    have pos : 0 < slots s := by
      by_contra bad
      apply st.more
      apply BitVec.eq_of_toNat_eq
      change slots s = 0
      omega
    let L := B+39+40*(slots s-1)
    have enough : 84845 ≤ L := by unfold L; omega
    have offer : orderBudget x.h x.p x.caller (LinkedSelection x) (atOffer d u) (atOffer d v)
        (L + credit (atOffer d u)) (L + credit (atOffer d v)) := by
      apply f.linkedOfferPairReceipt launch logged ready init keep roots left right more enough enough
      · intro i j dl dr hit hit'
        rw [← tree] at dl dr
        exact cont.hit reach st scan keep dl dr hit hit'
      · intro i j dl dr gl gr now _ _ dec
        rw [← tree] at dl dr gl gr
        obtain ⟨reloads,newState⟩ := st.next scan dl dr gl gr
        have path := ih (reload d i) (reload d j) (.next reach st scan dl dr gl gr)
          (reloads.held now) newState
        have same : slots (reload d i) = slots i := rfl
        exact (reloads.prependOrder path).weaken (by unfold L; omega) (by unfold L; omega)
    exact (scan.walk.prependOrder (step.prependOrder offer)).weaken (by unfold L; omega) (by unfold L; omega)

#print axioms linkedReceiptLoop


theorem linkedReceiptBucketLoop (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y)
    (init : nextBank .ht0 x.v) (tree : rootTree d = x.caller)
    (cont : LinkedReceiptCallbacks x d c q a b l r ys B) (room : 84845 ≤ B)
    (held : Held a b l r) (st : BucketState d c l r ys q) :
    orderBudget x.h x.p x.caller (LinkedSelection x) l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) :=
  linkedReceiptLoop f launch logged ready init tree cont room l r ys .start held st

#print axioms linkedReceiptBucketLoop

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap.Seek (HeapKept)
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Attached.Route (height)
open TopSeek (side)
open Reload
variable {h : Height} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {s t u v i j l r : MachineState} {x : Paid} {p q : Word} {xs ys : List Word}

theorem linkedReceiptBucketReads {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j →
      orderBudget x.h x.p x.caller (LinkedSelection x) i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  refine linkedReceiptBucketLoop f launch logged ready init (by rw [eq,x.rootTree_eq]) ⟨?_,?_⟩ room held st
  · intro s t u v i j p xs path now scan _ _ _ _ _
    exact (live.reach path).hit eq now scan
  · intro s t u v i j path now scan moved keep
    exact empty path now scan moved keep ((live.reach path).empty now scan moved)

#print axioms linkedReceiptBucketReads

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
