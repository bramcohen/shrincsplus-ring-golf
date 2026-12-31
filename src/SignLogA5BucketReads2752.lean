import SignLogOwnerRootTag2752
import SignLogA5OfferReads2752
import SignLogA5BucketLoop2752

/-! See SignLogA5BucketReads2752.md. -/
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

structure Sound (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  book : Book A c L s t
  fit : Values h A c s

theorem Layout.off (a : Layout h A c s) (f : OffCursor s u) (inv : Inventory h u c) :
    Layout h A c u := by
  have := Stores.Owner.Heap.width h
  exact ⟨inv,fun k lo hi =>
    (congrArg BitVec.toNat (f.start k (by omega))).trans (a.start k lo hi)⟩

theorem unchangedOff (f : OffCursor s u) : Unchanged s u := by
  intro z hz
  apply f
  rintro rfl
  exact absurd hz (by decide)

theorem Sound.off (a : Sound A c L s t) (f : OffCursor s u) (g : OffCursor t v)
    (inv : PairedInventory h c u v) : Sound A c L u v :=
  ⟨a.book.transport (a.book.left.off f inv.left) (a.book.right.off g inv.right)
    (unchangedOff f) (unchangedOff g),a.fit.transport a.book.left (unchangedOff f)⟩

theorem Layout.keep (a : Layout h A c s) (f : HeapKept s u) : Layout h A c u := by
  have := Stores.Owner.Heap.width h
  exact ⟨f.inventory a.inv,fun k lo hi =>
    (congrArg BitVec.toNat (f.first (show k < 128 by omega))).trans (a.start k lo hi)⟩

theorem unchangedAnswer (f : answered x h u i) : Unchanged u (reload h i) := by
  unfold answered at f
  intro z hz
  rcases hz with ⟨lo,hi⟩ | high
  · refine f.frame z ⟨by unfold Stores.OwnerOffer.Outside; omega,by omega,by omega,?_⟩ ?_ <;>
      rintro rfl <;> exact absurd lo (by decide)
  · exact callbackHeap f z (by omega)

theorem Sound.callback (a : Sound A c L u v) (f : answered x h u i) (g : answered x h v j) :
    Sound A c L (reload h i) (reload h j) := by
  have one : HeapKept u (reload h i) := callbackHeap f
  have two : HeapKept v (reload h j) := callbackHeap g
  exact ⟨a.book.transport (a.book.left.keep one) (a.book.right.keep two)
    (unchangedAnswer f) (unchangedAnswer g),a.fit.transport a.book.left (unchangedAnswer f)⟩

open Stores.Owner.LogRows (rootTag)

theorem Level.low (a : Level A c 0 p) (lay : Layout h A c s) : 0x104000 ≤ p.toNat := by
  obtain ⟨k,lo,hi,i,lt,rfl⟩ := a
  have size : 3 < h.count := by cases h <;> decide
  change 2 ≤ k at lo
  change k < 4 at hi
  obtain ⟨_,min,_,max⟩ := lay.span (j := k) (by omega) (by omega) lt
  rw [small (by omega)]
  exact min

def RootOrder (A c : ℕ → ℕ) (bit a b : Word) :=
  At A c 2 (if bit = 0 then a else b) ∧ At A c 3 (if bit = 0 then b else a)

structure Evidence (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState)
    (xs : List Word) : Prop extends Sound A c L s t where
  supplier : Level A c 0 (s.getReg .x20)
  live : ∀ z ∈ xs, Level A c 0 z
  order : ∀ z ∈ xs, RootOrder A c (s.getReg .x14) (s.getReg .x20) z
  keys : ∀ z ∈ xs, rootTag (s.getMem z) = rootTag (s.getMem (s.getReg .x20))

theorem Evidence.reach (a : Evidence A c L l r ys) (path : Reach x h c q l r ys s t xs) :
    Evidence A c L s t xs := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨step,_,src,nextState⟩ := st.nextWithStep scan left right gl gr
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    refine ⟨(ih.toSound.off f g scan.frames).callback left right,?_,fun z hz =>
      ih.live z (by simp [hz]),?_,?_⟩
    · rw [src]
      exact ih.supplier
    · intro z hz
      rw [nextState.left.bit,step,← st.left.bit,src]
      exact ih.order z (by simp [hz])
    · intro z hz
      have mem := ih.live z (by simp [hz])
      have keep (x : Word) (hx : Level A c 0 x) :=
        (unchangedAnswer left x (.inr (by have := hx.low ih.book.left; omega))).trans
          (unchangedOff f x (.inr (by have := hx.low ih.book.left; omega)))
      rw [src,keep z mem,keep _ ih.supplier]
      exact ih.keys z (by simp [hz])

theorem Evidence.hit (a : Evidence A c L s t (p::xs)) (eq : h = height x.p)
    (st : BucketState h c s t (p::xs) q) (scan : RootScan x.h x.p h c s t u v (p::xs) q) :
    OfferReads x (atOffer h u) ∧ AllReads x (atOffer h v) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have b := a.toSound.off f g scan.frames
  have pass := st.right.row.paid.trans st.left.row.paid.symm
  have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
  obtain ⟨_,roots,_,_⟩ := scan.offer st.left.caller st.right.caller st.drawn pass bit
    st.source st.twins
  have book : Book A c L (atOffer h u) (atOffer h v) := b.book.same rfl rfl
  have fit : Values h A c (atOffer h u) := b.fit.transport b.book.left (fun _ _ => rfl)
  have start : Starts A c (atOffer h u) := by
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
  refine ⟨(book.offerReads fit eq roots start).1,?_⟩
  intro X place
  exact (book.offerReads (p := X) fit (eq.trans (congrArg height place.symm)) roots start).2

theorem Evidence.empty (a : Evidence A c L s t []) (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q) (moved : Moved h c u v i j) :
    Sound A c L i j := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (a.toSound.off f g scan.frames).off (advanced node moved.left).1
    (advanced node' moved.right).1 moved.inv

def OnHit (P : MachineState → MachineState → Prop) (x : Paid) (h : Height) (c : ℕ → ℕ) (q : Word)
    (a b l r : MachineState) (ys : List Word) : Prop :=
  ∀ {s t u v i j p xs}, Reach x h c q l r ys s t (p::xs) →
    BucketState h c s t (p::xs) q → RootScan x.h x.p h c s t u v (p::xs) q →
    Held a b (atOffer h u) (atOffer h v) → answered x h u i → answered x h v j →
    i.getReg .x10 = 1 → j.getReg .x10 = 1 →
    OfferReads x (atOffer h u) → Issue.Opening.Typed i → P i j

theorem bucketReads {P : MachineState → MachineState → Prop} {a b e w y z : MachineState} {target B : ℕ}
    (f : Cross x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (post : OnHit P x h c q a b l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j →
      pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  refine bucketLoop f launch init (by rw [eq,x.rootTree_eq]) ⟨?_,?_⟩ room held st
  · intro s t u v i j p xs path now scan keep done other hit also
    have reads := (live.reach path).hit eq now scan
    exact ⟨reads,post path now scan keep done other hit also reads.1⟩
  · intro s t u v i j path now scan moved keep
    exact empty path now scan moved keep ((live.reach path).empty now scan moved)

#print axioms Level.low
#print axioms Layout.off
#print axioms unchangedOff
#print axioms Sound.off
#print axioms Layout.keep
#print axioms unchangedAnswer
#print axioms Sound.callback
#print axioms Evidence.reach
#print axioms Evidence.hit
#print axioms Evidence.empty
#print axioms bucketReads
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
