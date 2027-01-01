import Uniform2752LargeFirstReadAlignment
import Uniform2752LargeFirstMoveCount

/-! Exact multiplicity after averaging over independent block completions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Cases Refresh Ordering
open _root_.Alias29.Digest (Ticket)

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Donor.Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c)

abbrev localFills (t : Timeline) (c : Change) (z : Fin 11) :=
  Rank.Fill (t.state z.castSucc).1.val ((t.arrivals z).val - must (compulsory c z))

def filledCount (z : Fin 11) (u : localFills t c z) : ℕ :=
  let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
  let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
  let a := compulsory c z
  let m := (t.arrivals z).val - must a
  let y := Rank.completeSamples (f := a) (targetDirs (Event.path k r) z) u (x z).2
  let F := if a.isSome then Rank.forcedMatches a y.2.2 (Rank.forcedWord dirs (labels z)) else 16
  if hg : (C 0).card = (t.state z.castSucc).1.val then
    let g := (Ordering.listing _ hg).choose
    let E := ∀ j, (y.1 j).2 = dirs (g j)
    ∑ l : Fin m → Fin q with Function.Injective l ∧
      univ.image l = Ordering.additional (freshSet C) (labels z),
      Rank.alignment y.2.1 (turn C) dirs l E F
  else 0

def blockReads (z : Fin 11) : ℕ :=
  let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
  let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
  let a := compulsory c z
  let m := (t.arrivals z).val - must a
  if hg : (C 0).card = (t.state z.castSucc).1.val then
    let g := (Ordering.listing _ hg).choose
    ∑ l : Fin m → Fin q with Function.Injective l ∧
      univ.image l = Ordering.additional (freshSet C) (labels z),
      Rank.readAlignment (f := a) (targetDirs (Event.path k r) z) (x z).2
        (turn C) dirs g l (Rank.forcedWord dirs (labels z))
  else 0

theorem filled_count (z : Fin 11) :
    (∑ u, p.filledCount k t r v c labels x z u) =
      16^((t.arrivals z).val - must (compulsory c z) + 1) *
        p.blockReads k t r v c labels x z := by
  by_cases h : (Refresh.sameSite (bundle45 k v) (Event.path k r) z 0).card =
      (t.state z.castSucc).1.val
  · simp only [filledCount,blockReads,dif_pos h]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun l _ => Rank.alignment_reads _ _ _ _ _ l _
  simp only [filledCount,blockReads,dif_neg h,sum_const_zero,mul_zero]

theorem copies_reads :
    p.copies k t r v c labels x =
    (∏ z, 16^((t.arrivals z).val - must (compulsory c z) + 1)) *
      ∏ z, p.blockReads k t r v c labels x z := by
  refine Eq.trans (Fintype.prod_sum (p.filledCount k t r v c labels x)).symm ?_
  simp_rw [filled_count]
  rw [prod_mul_distrib]

#print axioms filled_count
#print axioms copies_reads
end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
