import Uniform2752LargeFirstArrivalEdge

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame
open Contacts Donor Contacts.Sieve.Large Contacts.Sieve.Small Ordering Refresh

theorem same_run {q : ℕ} (p : Tapes (Fin q)) (w : Path) (z : Fin 11) :
    ∀ i j, i ≤ j → j < 4 → ∀ x ∈ sameSite p w z i,
      x ∈ sameSite p w z (j+1) → x ∈ sameSite p w z j := by
  intro i j le hj x hi hnext
  let a : Path := ⟨p.pos x,p.dir x,p.follows x⟩
  exact mem_filter.mpr ⟨mem_univ _,Rank.persist a w (4*z.val) i j le hj
    (mem_filter.mp hi).2 (mem_filter.mp hnext).2⟩

theorem forced_turn {xs : List Arc} {ys : List Marker} {j q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q} {t : Timeline}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, inside a) (r : Contacts.Sieve.Small.Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    (z : Fin 11) (i : Fin 4) (date : 4*z.val+i.val = j+1+age xs ys r)
    (atA : (p.pos l (4*z.val+i.val)).val = siteA w (4*z.val+i.val))
    (forced : selectedChange w j xs (enters p w l (4*z.val+i.val)) = .forced (4*z.val+i.val))
    (counts : tapeCounts p w t) :
    let C := sameSite p w z
    l ∈ freshSet C ∧ turn C l = i ∧ l ∉ C 0 ∧
      0 < (t.arrivals z).val ∧ (additional (freshSet C) (some l)).card + 1 = (t.arrivals z).val := by
  intro C
  obtain ⟨_,ne,act⟩ := route_arrival e pos r mark date atA
  have after : p.pos l (4*z.val+i.val+1) = w.site (4*z.val+i.val+1) := by
    by_contra miss
    rw [if_neg miss] at act
    rw [act] at forced
    contradiction
  have entry : l ∈ C (i.val+1) := mem_filter.mpr ⟨mem_univ _,by simpa only [Nat.add_assoc] using after⟩
  have before : l ∉ C i.val := fun h => ne (mem_filter.mp h).2
  have fresh : l ∈ freshSet C :=
    mem_biUnion.mpr ⟨i.val,mem_range.mpr i.isLt,mem_sdiff.mpr ⟨entry,before⟩⟩
  obtain ⟨slot,out⟩ := unique_turn C (same_run p w z) i entry before
  refine ⟨fresh,slot,out,?_⟩
  rw [(counts z).2.2]
  change 0 < (freshSet C).card ∧ ((freshSet C).erase l).card + 1 = (freshSet C).card
  exact ⟨card_pos.mpr ⟨l,fresh⟩,card_erase_add_one fresh⟩

end BoundaryFrame
namespace BoundaryFrame
open Contacts Ordering Refresh

theorem tape_schedule {q : ℕ} {p : Tapes (Fin q)} {w : Path} {t : Timeline}
    (counts : tapeCounts p w t) (z : Fin 11)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (sameSite p w z))
    (m : ℕ) (hm : (t.arrivals z).val - must (f.map (turn (sameSite p w z))) = m)
    (price : (Fin m → Fin 4) → (Fin m → Fin q) → ℚ)
    (pos : ∀ a g, 0 ≤ price a g) (x : ℚ)
    (cover : ∀ (a : Fin m → Fin 4) (g : Fin m → Fin q), Function.Injective g →
      univ.image g = additional (freshSet (sameSite p w z)) f →
      (∀ i, f ≠ some (g i) ∧ g i ∉ sameSite p w z 0 ∧
        g i ∈ sameSite p w z ((a i).val+1) ∧ g i ∉ sameSite p w z (a i).val) →
      x ≤ price a g) :
    x ≤ (∑ a, ∑ g, price a g) / (m.factorial : ℚ) := by
  rw [(counts z).2.2] at hm
  refine schedule (sameSite p w z) (same_run p w z) f hf m hm price pos x ?_
  intro a g inj im run
  apply cover a g inj im
  intro i
  refine ⟨?_,run i⟩
  intro eq
  have mem : g i ∈ additional (freshSet (sameSite p w z)) f := by
    rw [← im]
    exact mem_image_of_mem g (mem_univ i)
  rw [eq,additional] at mem
  exact (notMem_erase _ _) mem

end BoundaryFrame
#print axioms BoundaryFrame.same_run
#print axioms BoundaryFrame.forced_turn
#print axioms BoundaryFrame.tape_schedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
