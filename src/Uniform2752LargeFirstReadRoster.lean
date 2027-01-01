import Uniform2752LargeFirstReadNames

/-! Compute each boundary set using only the initial set, the names
assigned at earlier blocks and the fixed history. Off the admissible
prefixes the fallback is the empty set. -/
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

def roster : ℕ → Finset (Fin q)
  | 0 => S
  | n+1 =>
    if h : n < 11 then
      let z : Fin 11 := ⟨n,h⟩
      let B := roster n
      if size : B.card = (t.state z.castSucc).1.val then
        Rank.survivors (f := compulsory c z) (Event.path k r) (4*z.val) (x z).2
          (Ordering.listing B size).choose (y z) (labels z)
      else ∅
    else ∅

theorem roster_prefix (labels' : Fin 11 → Option (Fin q))
    (y' : (z : Fin 11) → Naming q t c z) (n : ℕ)
    (same : ∀ z : Fin 11, z.val < n → labels z = labels' z ∧ y z = y' z) :
    p.roster k t r S c labels x y n = p.roster k t r S c labels' x y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier := ih (fun z hz => same z (by omega))
    rw [roster,roster]
    by_cases h : n < 11
    · obtain ⟨ha,hb⟩ := same ⟨n,h⟩ (Nat.lt_succ_self n)
      simp only [dif_pos h,earlier,ha,hb]
    simp only [dif_neg h]

variable (v : Fin q → Donor.Tape45 (Event.width k))

def actualSet (n : ℕ) :=
  univ.filter fun l => (bundle45 k v).pos l (4*n) = (Event.path k r).site (4*n)

theorem roster_eq
    (start : actualSet k r v 0 = S)
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
                 (∀ l, labels z = some l → l ∈ freshSet C) ∧
                   (labels z).map (turn C) = compulsory c z)
    (names : ∀ z, y z ∈ p.blockNames k t r v c labels x z)
    (n : ℕ) (le : n ≤ 11) :
    p.roster k t r S c labels x y n = actualSet k r v n := by
  induction n with
  | zero => exact start.symm
  | succ n ih =>
    let z : Fin 11 := ⟨n,le⟩
    have eq : Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 =
        p.roster k t r S c labels x y n := (ih (by omega)).symm
    have size : (p.roster k t r S c labels x y n).card = (t.state z.castSucc).1.val :=
      (congrArg Finset.card eq.symm).trans (counts z).1.symm
    rw [roster,dif_pos (show n < 11 from le)]
    dsimp only
    rw [dif_pos size]
    refine (p.next_centers k t r v c labels x z _ size eq
      (fits z).1 (fits z).2 _ (names z)).symm.trans ?_
    unfold actualSet Refresh.sameSite
    rw [Nat.mul_succ]

#print axioms roster_prefix
#print axioms roster_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
