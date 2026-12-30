import Uniform2752LargeFirstReadLineup
import Uniform2752LargeFirstRecordedSum

/-! Deterministic propagation through one named block. The listing
of the entering set is fixed before the block's new labels are used. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Donor.Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (z : Fin 11)

theorem centers_eq :
    Refresh.sameSite (bundle45 k v) (Event.path k r) z =
      Rank.centers (paths45 k v) (Event.path k r) (4*z.val) := by
  funext i
  ext y
  simp only [Refresh.sameSite,Rank.centers,mem_filter,mem_univ,true_and]
  rfl

theorem named_lineup (B : Finset (Fin q)) (size : B.card = (t.state z.castSucc).1.val)
    (start : Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 = B)
    (hf : ∀ l, labels z = some l →
      l ∈ freshSet (Refresh.sameSite (bundle45 k v) (Event.path k r) z))
    (slot : (labels z).map (turn (Refresh.sameSite (bundle45 k v) (Event.path k r) z)) =
      compulsory c z)
    (y : Naming q t c z) (hy : y ∈ p.blockNames k t r v c labels x z) :
    Function.Injective y ∧
    Rank.Lineup (f := compulsory c z) (paths45 k v) (Event.path k r) (4*z.val) (x z).2
      (Ordering.listing B size).choose y (labels z) := by
  subst B
  simp only [blockNames,dif_pos size,mem_filter,mem_univ,true_and] at hy
  obtain ⟨⟨inj,im⟩,read⟩ := hy
  refine ⟨inj,?_⟩
  rw [centers_eq] at im hf slot
  refine Rank.lineup _ _ _ _ _ _ _ ?_ im hf slot ?_
  · rw [← centers_eq]
    exact (Ordering.listing _ size).choose_spec.2
  rw [← centers_eq]
  exact read

theorem next_centers (B : Finset (Fin q)) (size : B.card = (t.state z.castSucc).1.val)
    (start : Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 = B)
    (hf : ∀ l, labels z = some l →
      l ∈ freshSet (Refresh.sameSite (bundle45 k v) (Event.path k r) z))
    (slot : (labels z).map (turn (Refresh.sameSite (bundle45 k v) (Event.path k r) z)) =
      compulsory c z)
    (y : Naming q t c z) (hy : y ∈ p.blockNames k t r v c labels x z) :
    Refresh.sameSite (bundle45 k v) (Event.path k r) z 4 =
      Rank.survivors (f := compulsory c z) (Event.path k r) (4*z.val) (x z).2
        (Ordering.listing B size).choose y (labels z) := by
  rw [centers_eq]
  exact (p.named_lineup k t r v c labels x z B size start hf slot y hy).2.finish

#print axioms named_lineup
#print axioms next_centers
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
