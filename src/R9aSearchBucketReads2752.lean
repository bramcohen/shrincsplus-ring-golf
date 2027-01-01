import R9aSearchBucketLoop2752
import SignLogA5BucketReads2752

/-! See R9aTraversal2752.md. -/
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
  {s t u v i j l r : MachineState} {x : Duo} {p q : Word} {xs ys : List Word}

theorem unchangedAnswerAcross (f : answeredAcross x h u i) : Unchanged u (reload h i) := by
  unfold answeredAcross at f
  intro z hz
  rcases hz with ⟨lo,hi⟩ | high
  · refine f.frame z ⟨by unfold Stores.OwnerOffer.Outside; omega,by omega,by omega,?_⟩ ?_ <;>
      rintro rfl <;> exact absurd lo (by decide)
  · exact callbackHeap f z (by omega)

theorem Sound.callbackAcross (a : Sound A c L u v) (f : answeredAcross x h u i) (g : answeredAcross x h v j) :
    Sound A c L (reload h i) (reload h j) := by
  have one : HeapKept u (reload h i) := callbackHeap f
  have two : HeapKept v (reload h j) := callbackHeap g
  exact ⟨a.book.transport (a.book.left.keep one) (a.book.right.keep two)
    (unchangedAnswerAcross f) (unchangedAnswerAcross g),a.fit.transport a.book.left (unchangedAnswerAcross f)⟩

theorem Evidence.reachAcross (a : Evidence A c L l r ys) (path : ReachAcross x h c q l r ys s t xs) :
    Evidence A c L s t xs := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨_,src,_⟩ := st.nextWithSource scan left right gl gr
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    refine ⟨(ih.toSound.off f g scan.frames).callbackAcross left right,?_,fun z hz =>
      ih.live z (by simp [hz])⟩
    rw [src]
    exact ih.supplier

theorem Evidence.hitAcross (a : Evidence A c L s t (p::xs)) (eq : h = height x.p)
    (st : BucketState h c s t (p::xs) q) (scan : RootScan x.h x.p h c s t u v (p::xs) q) :
    readsAt x.p x.a (atOffer h u) ∧ readsAt x.p x.b (atOffer h v) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have b := a.toSound.off f g scan.frames
  have pass := st.right.row.paid.trans st.left.row.paid.symm
  have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
  obtain ⟨_,roots,_,_⟩ := scan.offer st.left.caller st.right.caller st.drawn pass bit
    st.source st.twins
  have book : Book A c L (atOffer h u) (atOffer h v) := b.book.same rfl rfl
  have fit : Values h A c (atOffer h u) := b.fit.transport b.book.left (fun _ _ => rfl)
  apply readAcross (x := x) book fit eq roots
  have draw : u.getReg .x20 = s.getReg .x20 := scan.out.left.regs .x20 (by unfold scratch; decide)
  obtain ⟨first,_,_,_⟩ := scan.out.next p xs rfl
  have seen := a.supplier
  have found := a.live p (by simp)
  constructor
  · change Level A c 0 (orderedLeft u)
    rw [orderedLeft,first,BitVec.add_sub_cancel,draw]
    split <;> assumption
  · change Level A c 0 (orderedRight u)
    rw [orderedRight,first,BitVec.add_sub_cancel,draw]
    split <;> assumption

theorem Evidence.emptyAcross (a : Evidence A c L s t []) (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q) (moved : Moved h c u v i j) :
    Sound A c L i j := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (a.toSound.off f g scan.frames).off (advanced node moved.left).1
    (advanced node' moved.right).1 moved.inv

theorem bucketReadsAcross {a b : MachineState} {B : ℕ}
    (f : Starting x a b)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (empty : ∀ {s t u v i j}, ReachAcross x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j →
      pairBudget x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudget x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  refine bucketLoopAcross f (by rw [eq,x.rootTree_eq]) ⟨?_,?_⟩ room held st
  · intro s t u v i j p xs path now scan _ _ _ _ _
    exact (live.reachAcross path).hitAcross eq now scan
  · intro s t u v i j path now scan moved keep
    exact empty path now scan moved keep ((live.reachAcross path).emptyAcross now scan moved)

#print axioms unchangedAnswerAcross
#print axioms Sound.callbackAcross
#print axioms Evidence.reachAcross
#print axioms Evidence.hitAcross
#print axioms Evidence.emptyAcross
#print axioms bucketReadsAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
