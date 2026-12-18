import TrioMove
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (i : Fin 31) (B C : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def moves := ∀ n, C n = B n ∨ C n = swap (B n)
theorem joinMove (h : moves i B C) : joined i B R p = joined i C R p := by
  have w : width (U i) 13 = 3 := rfl
  have move (n) (r d : ℕ) (hr : r < 14) (hd : d ≤ width (U i) r) (ne : r=13 → d ≤ 2) :
      pos (U i) (tag (B n) 0) r d = pos (U i) (tag (C n) 0) r d := by
    rcases h n with a|a
    · rw [a]
    · rw [a]; exact stays _ _ hr hd ne
  have see (r d x : ℕ) (hr : r < 14) (hd : d ≤ width (U i) r) (ne : r=13 → d ≤ 2) :
      visit (U i) (sites B 0) r d x ↔ visit (U i) (sites C 0) r d x := by
    constructor
    · rintro ⟨_,⟨n,rfl⟩,a⟩; exact ⟨_,⟨n,rfl⟩,(move n r d hr hd ne).symm.trans a⟩
    · rintro ⟨_,⟨n,rfl⟩,a⟩; exact ⟨_,⟨n,rfl⟩,(move n r d hr hd ne).trans a⟩
  have clear2 (x : ℕ) : Known (U i) (sites B 0) 13 2 x ↔ Known (U i) (sites C 0) 13 2 x := by
    rw [TrioRepair.projection,TrioRepair.projection]
    have e n := congrArg (fun t : ℕ => t%256) (move n 13 2 (by decide) (by omega) (fun _=>le_rfl))
    constructor
    · rintro ⟨_,⟨n,rfl⟩,a⟩; exact ⟨_,⟨n,rfl⟩,(e n).symm.trans a⟩
    · rintro ⟨_,⟨n,rfl⟩,a⟩; exact ⟨_,⟨n,rfl⟩,(e n).trans a⟩
  have fix (s a) : forced i B R p s a ↔ forced i C R p s a := by
    unfold forced
    refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun _ =>
      forall_congr' fun d => forall_congr' fun hd => forall_congr' fun nd => ?_
    rw [see r (d+1) _ hr hd (by intro e; subst r; omega)]
    apply or_congr Iff.rfl
    apply or_congr
    · by_cases he : r=13 ∧ 1≤d
      · have de : d=1 := by obtain ⟨rfl,_⟩ := he; omega
        rw [he.1,de]; exact and_congr_right fun _ => and_congr_right fun _ => clear2 _
      · tauto
    · apply exists_congr
      intro n
      rcases h n with b|b
      · rw [b]
      · rw [b,staysSib (U i) (B n) hr hd nd]
  unfold joined
  simp_rw [fix]
#print axioms joinMove
end
end Short2755.Primary.TrioCross
