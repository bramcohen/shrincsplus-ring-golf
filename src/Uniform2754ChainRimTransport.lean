import Uniform2754ChainRimBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack








theorem countedSame {b c : ℕ} (h : radix b = radix c) (l : Paths.lookup b = Paths.lookup c)
    (e : Paths.cap b = Paths.cap c) (t : Fin 4 → ℕ) (r : Run) :
    quickCount b t r = quickCount c t r := by
  have z : readily b t (r.atom 1).visit ↔ readily c t (r.atom 1).visit := by
    simp only [readily,e]
  unfold quickCount
  dsimp only
  rw [if_congr z (show spanCount b t (r.atom 1).lo (r.atom 1).hi = spanCount c t (r.atom 1).lo (r.atom 1).hi from ?_) rfl]
  have a (i j : ℕ) : Paired.selected b t i j = Paired.selected c t i j := by
    funext y
    simp only [Paired.selected,e]
  have p : Paths.packed b = Paths.packed c := by rw [Paths.packed,Paths.packed,h,l]
  unfold spanCount
  rw [a]
  unfold cnt chunk
  rw [p]

theorem sameEntries {u v b c : ℕ} (h : radix b = radix c)
    (l : Paths.lookup b = Paths.lookup c) (e : Paths.cap b = Paths.cap c)
    (s : starts u b = starts v c) (n : ℕ) (t : Fin 4 → ℕ) :
    quickProfile u b n t = quickProfile v c n t := by
  simp only [quickProfile,quickLine,Paired.menu,s,countedSame h l e]

theorem transport {u v : ℕ} {b c : Fin 11} {n : ℕ} {L : Catalogue}
    (h : radix b.val = radix c.val) (l : Paths.lookup b.val = Paths.lookup c.val)
    (e : Paths.cap b.val = Paths.cap c.val) (s : starts u b.val = starts v c.val)
    (ok : Listed L v c n) : Listed L u b n := by
  intro x
  obtain ⟨a,g⟩ := ok x
  refine ⟨?_,by rw [h,g]⟩
  apply List.all_eq_true.mpr
  intro i _
  let j : Fin (radix c.val) := Fin.cast h i
  have good := List.all_eq_true.mp a j (List.mem_finRange _)
  have t : testRank b.val i (maskFlags x) = testRank c.val j (maskFlags x) := by
    funext p
    simp only [testRank,e,Paths.vec,Paths.digitAt,
      show (4*b.val+p.val)%4=p.val by omega,show (4*c.val+p.val)%4=p.val by omega,
      l,j,Fin.val_cast]
  simp only [catalogueCheck,t,sameEntries h l e s]
  exact good

theorem middleListed {u : ℕ} {b : Fin 11} {n : ℕ} {L : Catalogue}
    (lo : 2 ≤ b.val) (hi : b.val < 8) (h : Listed L 16 7 n) : Listed L u b n := by
  have z : b.val ≠ 0 := by omega
  have t : b.val ≠ 1 := by omega
  apply transport _ _ _ _ h
  · simp [radix,show ¬b.val < 2 by omega,hi]
  · simp [Paths.lookup,z,t,hi]
  · simp [Paths.cap,z,t,hi]
  · simp [starts,z,t]

theorem rootListed {u n : ℕ} {L : Catalogue}
    (h : Listed L 16 0 n) : Listed L u 0 n := transport rfl rfl rfl rfl h

theorem endListed {u n : ℕ} {L : Catalogue}
    (h : Listed L 16 8 n) : Listed L u 8 n := transport rfl rfl rfl rfl h

theorem secondListed {u n : ℕ} {L : Catalogue}
    (z : u ≠ 16) (t : u ≠ 32) (h : Listed L 64 1 n) : Listed L u 1 n := by
  apply transport rfl rfl rfl _ h
  simp [starts,z,t]

