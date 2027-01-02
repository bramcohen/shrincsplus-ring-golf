import Uniform2752LargeFirstReadSupport
import Uniform2752LargeFirstReadCopies

/-! For a fixed history, count each admissible ordering once. The
factor for the observed bits is independent of tapes and names. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Cases Refresh Ordering
open _root_.Alias29.Digest (Ticket)

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Donor.Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c)

abbrev Naming (q : ℕ) (t : Timeline) (c : Change) (z : Fin 11) :=
  Fin ((t.arrivals z).val - must (compulsory c z)) → Fin q

def blockNames (z : Fin 11) : Finset (Naming q t c z) :=
  let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
  let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
  let a := compulsory c z
  if hg : (C 0).card = (t.state z.castSucc).1.val then
    let g := (Ordering.listing _ hg).choose
    let names := univ.filter fun l : Naming q t c z =>
      Function.Injective l ∧ univ.image l = Ordering.additional (freshSet C) (labels z)
    names.filter fun l =>
      Rank.recorded (f := a) (targetDirs (Event.path k r) z) (x z).2
        (turn C) dirs g l (Rank.forcedWord dirs (labels z))
  else ∅

def blockPower (z : Fin 11) : ℕ :=
  Rank.bitsFactor (f := compulsory c z) (targetDirs (Event.path k r) z) (x z).2

theorem block_factor (z : Fin 11) :
    p.blockReads k t r v c labels x z =
      (p.blockNames k t r v c labels x z).card * p.blockPower k t r c x z := by
  by_cases h : (Refresh.sameSite (bundle45 k v) (Event.path k r) z 0).card =
      (t.state z.castSucc).1.val
  · simp only [blockReads,blockNames,blockPower,dif_pos h,Rank.test_alignment]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  simp only [blockReads,blockNames,dif_neg h,card_empty,zero_mul]


theorem count_names :
    (univ.filter fun y : (z : Fin 11) → Naming q t c z =>
      ∀ z, y z ∈ p.blockNames k t r v c labels x z).card =
    ∏ z, (p.blockNames k t r v c labels x z).card := by
  refine Eq.trans ?_ ((Rank.pi_count (fun z l => l ∈ p.blockNames k t r v c labels x z)).trans ?_)
  · exact Rank.same_card _ _ _ _ fun _ => Iff.rfl
  apply prod_congr rfl
  intro z _
  apply congrArg Finset.card
  ext l
  simp

#print axioms block_factor
#print axioms count_names
end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
