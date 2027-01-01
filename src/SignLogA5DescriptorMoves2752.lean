import SignLogA5Descriptors2752

/-! See SignLogA5Descriptors2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (menu_update baseAt)
open Stores.OwnerOffer.Callback (Resume)
open Reload (answered reload callbackHeap)
variable {A c : ℕ → ℕ} {L M : Finset (Slot h)} {b d : MachineState} {r : ℕ}

theorem Transfer.update (h : Height) (up : Update s u j 1) (stable : StableWords s u)
    (packet : u.getMem 0x2008 = s.getMem 0x2008) : Transfer h s u := by
  refine ⟨?_,stable.pos,.inl packet⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  have fp := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat up.bound
  refine up.keep _ (by omega) (by omega) ?_ ?_
  · intro eq
    rw [eq,fp] at span
    omega
  · intro eq
    have val : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at span
    omega

theorem Transfer.callback {x : Paid} (f : answered x h s u)
    (resume : Resume (rootTree h) (atOffer h s) u) : Transfer h s (reload h u) := by
  unfold answered at f
  refine ⟨?_,(Preserved.callback f.frame).pos,.inr resume.pos⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  exact callbackHeap f _ (by omega)

theorem Descriptors.tip (f : Descriptors h p s t) (a : Book A c L s t)
    {q second : Hash} {len : ℕ} (walk : OwnerWalkFor q second p s t u v len)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (l : AtTip h c s j) (z : AtTip h c t j)
    (left : OfferAt p s) (right : OfferAt p t)
    (out : Append.ExtendedFor q second M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Descriptors h p u v := by
  have := width h
  obtain ⟨_,_,x,y,_⟩ := out.calls
  have one := menu_update (j := j) (by omega) (l.entry a.left leaf hi).1 x
  have two := menu_update (j := j) (by omega) (z.entry a.right leaf hi).1 y
  exact f.move (Transfer.update h one walk.left
    (x.position.trans (BitVec.eq_of_toNat_eq (left.pos.trans f.left.tree.symm))))
    (Transfer.update h two walk.right
    (y.position.trans (BitVec.eq_of_toNat_eq (right.pos.trans f.right.tree.symm))))

theorem Descriptors.matchPairFor (f : Descriptors h p s t) (ok : Sound A c L s t) (oracle : Hash)
    {g : Hash} (answers : JoinAnswers oracle g p)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalkFor oracle g p s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 ∧ Descriptors h p u v := by
  have header := f.left.headers j (by omega) hi
  have tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536 := by
    rw [header]
    exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.residue (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.plan h) hi (by omega)
  obtain ⟨u,v,walk,book,one,two,write,veto⟩ :=
    ok.matchPair oracle p answers l z deep hi draw room (f.limits j (by omega) (by omega))
      (f.divisors (j/2) (by omega) (by omega))
      ((f.right.headers j (by omega) hi).trans header.symm) tag
      (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm)) f.left.tree same
  exact ⟨u,v,walk,book,one,two,write,veto,f.move (Transfer.update h one.update walk.left one.tree)
    (Transfer.update h two.update walk.right two.tree)⟩

theorem Descriptors.matchPair (f : Descriptors h p s t) (ok : Sound A c L s t) (oracle : Hash)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalk oracle p s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 ∧ Descriptors h p u v :=
  f.matchPairFor ok oracle (g := oracle) (by intro _ _ _; rfl) l z deep hi draw room same

#print axioms Descriptors.matchPairFor
#print axioms Transfer.update
#print axioms Transfer.callback
#print axioms Descriptors.tip
#print axioms Descriptors.matchPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
