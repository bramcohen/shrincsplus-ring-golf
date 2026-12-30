import Uniform2752LargeFirstReadSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def entering (z : Fin 11) (i : Fin (t.state z.castSucc).1.val) :=
  p.entryLabel k t r S c labels x y fallback ⟨z,i⟩

structure Active : Prop where
  start : actualSet k r v 0 = S
  counts : tapeCounts (bundle45 k v) (Event.path k r) t
  fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
              (∀ l, labels z = some l → l ∈ freshSet C) ∧
                (labels z).map (turn C) = compulsory c z
  names : ∀ z, y z ∈ p.blockNames k t r v c labels x z

variable (ok : p.Active k t r S c labels x y v) (z : Fin 11)

include ok in
theorem entering_lineup :
    Function.Injective (p.entering k t r S c labels x y fallback z) ∧
    univ.image (p.entering k t r S c labels x y fallback z) =
      Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 ∧
    Function.Injective (y z) ∧
    Rank.Lineup (f := compulsory c z) (paths45 k v) (Event.path k r) (4*z.val) (x z).2
      (p.entering k t r S c labels x y fallback z) (y z) (labels z) := by
  let C := p.roster k t r S c labels x y z.val
  have eq : Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 = C :=
    (p.roster_eq k t r S c labels x y v ok.start ok.counts ok.fits ok.names z.val z.isLt.le).symm
  have size : C.card = (t.state z.castSucc).1.val :=
    (congrArg Finset.card eq.symm).trans (ok.counts z).1.symm
  have g : p.entering k t r S c labels x y fallback z = (Ordering.listing C size).choose := by
    funext i
    exact dif_pos size
  rw [g,eq]
  exact ⟨(Ordering.listing C size).choose_spec.1,(Ordering.listing C size).choose_spec.2,
    p.named_lineup k t r v c labels x z C size eq (ok.fits z).1 (ok.fits z).2 (y z) (ok.names z)⟩

#print axioms entering_lineup
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
