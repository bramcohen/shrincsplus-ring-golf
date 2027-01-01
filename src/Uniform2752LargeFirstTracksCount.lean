import Uniform2752LargeFirstForcedCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Cases Donor Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem tracks_count (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (z : Fin 11) (f : Option (Fin q)) (L : Law) (a : Option (Fin 4)) (i : FirstState) (m : Fin 15)
    (x : Rank.Atoms (Paths.radix z.val) L a i m) :
    let C := sameSite (bundle45 k v) (Event.path k r) z
    let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
    ∀ (hg : (C 0).card = i.1.val)
      (hb : (additional (freshSet C) f).card = m.val-must a), f.map (turn C) = a →
      let g := (Ordering.listing _ hg).choose
      let b := (Ordering.listing _ hb).choose
      let P := (∀ j, (x.2.1 j).2 = dirs (g j)) ∧
        (∀ j, (x.2.2.1 j).1.val = turn C (b j))
      (univ.filter fun y : (Fin (m.val-must a) → Fin 4 → Bool) × (Fin 4 → Bool) =>
        tracks k r v z f (L := L) (a := a) (i := i) (m := m)
          (x.1,Rank.padSamples (f := a) y.1 y.2 x.2)).card =
        @ite ℕ P (Classical.propDecidable P) ((∏ j, Rank.dirMatches (x.2.2.1 j).1.val.succ (x.2.2.1 j).2 (dirs (b j))) *
          (if a.isSome then Rank.forcedMatches a x.2.2.2 (Rank.forcedWord dirs f) else 16)) 0 := by
  intro C dirs hg hb eq g b P
  refine Eq.trans ?_ (Rank.pad_pair_count x.2.2.1 (fun j => dirs (b j))
    a x.2.2.2 (Rank.forcedWord dirs f) P)
  refine Rank.same_card _ _ _ _ fun y => ?_
  have forced := Rank.forced_iff dirs f (turn C) a eq x.2.2.2 y.2
  constructor
  · rintro ⟨g',b',⟨_,rfl⟩,⟨_,rfl⟩,_,_,_,_,ent,arr,last⟩
    exact ⟨⟨ent,fun j => (arr j).1⟩,fun j => (arr j).2,forced.mp last⟩
  rintro ⟨⟨ent,slots⟩,arr,last⟩
  have eg := (Ordering.listing _ hg).choose_spec
  have eb := (Ordering.listing _ hb).choose_spec
  exact ⟨g,b,⟨hg,rfl⟩,⟨hb,rfl⟩,eg.1,eg.2,eb.1,eb.2,ent,
    fun j => ⟨slots j,arr j⟩,forced.mpr last⟩

end Refresh
#print axioms Refresh.tracks_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
