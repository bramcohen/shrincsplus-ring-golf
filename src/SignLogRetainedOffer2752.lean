import SignLogRetainedBucket2752

/-! See SignLogRetainedDirectory2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
variable {x : Paid} {l r v y z : MachineState} {L : Finset (Cache.Slot h)}
  {q ptr : Word} {xs ys : List Word}

open Stores.Owner.LogRows (rootTag)

structure OwnerView (x : Paid) (A c : ℕ → ℕ) (L : Finset (Cache.Slot h)) (s : MachineState) : Prop where
  origins : Origins x h A c L s
  lane : Live.Lane A c L s
  hot : ∀ z, Cache.Hot s z ↔ z ∈ L
  first : At A c 2 (s.getReg .x17)
  second : At A c 3 (s.getReg .x18)
  keys : rootTag (s.getMem (s.getReg .x17)) = rootTag (s.getMem (s.getReg .x18))

theorem Evidence.pairedBook (live : Evidence A c L s t (ptr::xs))
    (st : BucketState h c s t (ptr::xs) q)
    (scan : RootScan x.h x.p h c s t u v (ptr::xs) q) :
    Book A c L (atOffer h u) (atOffer h v) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have b := live.toSound.off f g scan.frames
  exact b.book.same rfl rfl

#print axioms Evidence.pairedBook

theorem Evidence.view (live : Evidence A c L s t (ptr::xs))
    (born : Origins x h A c L s) (st : BucketState h c s t (ptr::xs) q)
    (scan : RootScan x.h x.p h c s t u v (ptr::xs) q) :
    OwnerView x A c L (atOffer h u) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have b := live.toSound.off f g scan.frames
  have book : Book A c L (atOffer h u) (atOffer h v) := b.book.same rfl rfl
  have fit : Values h A c (atOffer h u) := b.fit.transport b.book.left (fun _ _ => rfl)
  have draw : u.getReg .x20 = s.getReg .x20 := scan.out.left.regs .x20 (by unfold scratch; decide)
  have bit : u.getReg .x14 = s.getReg .x14 := scan.out.left.regs .x14 (by unfold scratch; decide)
  obtain ⟨first,_,_,_⟩ := scan.out.next ptr xs rfl
  have order := live.order ptr (by simp)
  refine ⟨born.offer live.book.left st scan,(book.lanes fit).1,book.cache.left,?_,?_,?_⟩
  · change At A c 2 (orderedLeft u)
    rw [orderedLeft,first,BitVec.add_sub_cancel,draw,bit]
    exact order.1
  · change At A c 3 (orderedRight u)
    rw [orderedRight,first,BitVec.add_sub_cancel,draw,bit]
    exact order.2
  · have keep (z : Word) (hz : Level A c 0 z) : u.getMem z = s.getMem z :=
      unchangedOff f z (.inr (by have := hz.low live.book.left; omega))
    have key := live.keys ptr (by simp)
    change rootTag (u.getMem (orderedLeft u)) = rootTag (u.getMem (orderedRight u))
    rw [orderedLeft,orderedRight,first,BitVec.add_sub_cancel,draw]
    by_cases e : u.getReg .x14 = 0
    · rw [if_pos e,if_pos e,keep ptr (live.live ptr (by simp)),keep _ live.supplier]
      exact key.symm
    · rw [if_neg e,if_neg e,keep ptr (live.live ptr (by simp)),keep _ live.supplier]
      exact key

theorem Origins.view (o : Origins x h A c L l) (a : Evidence A c L l r ys)
    (path : Reach x h c q l r ys s t (ptr::xs)) (st : BucketState h c s t (ptr::xs) q)
    (scan : RootScan x.h x.p h c s t u v (ptr::xs) q) :
    OwnerView x A c L (atOffer h u) :=
  (a.reach path).view (o.reach a path) st scan

#print axioms Evidence.view
#print axioms Origins.view
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
