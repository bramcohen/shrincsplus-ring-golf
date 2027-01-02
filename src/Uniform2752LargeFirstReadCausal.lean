import Uniform2752LargeFirstReadActive

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

section
variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def entryDir (i : Entries t) :=
  Rank.runDir (Event.path k r) (4*i.1.val)
    (Rank.entryEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

def extraDir (i : Extras t c) :=
  Rank.incomingDir (Event.path k r) (4*i.1.val) (p.extraTurn k t c x i)
    (Rank.extraEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

def fixedDir (i : Fixed c) :=
  Rank.incomingDir (Event.path k r) (4*i.1.val) ((compulsory c i.1).getD 0).val
    (Rank.fixedEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem entry_witness (i : Entries t) :
    (p.entryPoint k t r c x i).witness
      (paths45 k v (p.entryLabel k t r S c labels x y fallback i))
      (p.entryDir k t r c x i) :=
  ((p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.entries i.2).witness

theorem extra_witness (i : Extras t c) :
    (p.extraPoint k t r c x i).witness (paths45 k v (extraLabel t c y i))
      (p.extraDir k t r c x i) :=
  ((p.entering_lineup k t r S c labels x y (extraLabel t c y i) v ok i.1).2.2.2.extras i.2).witness false

theorem fixed_witness (i : Fixed c) (l : Fin q) (hl : labels i.1 = some l) :
    (p.fixedPoint k t r c x i).witness (paths45 k v l) (p.fixedDir k t r c x i) := by
  obtain ⟨j,h⟩ := (p.entering_lineup k t r S c labels x y l v ok i.1).2.2.2.fixed l hl
  have eq : j = i.2 := by
    have le : must (compulsory c i.1) ≤ 1 := by unfold must; split <;> omega
    exact Fin.ext (by omega)
  subst j
  exact h.witness true

theorem entry_extra_ne (z : Fin 11) (i : Fin (t.state z.castSucc).1.val)
    (j : Fin ((t.arrivals z).val - must (compulsory c z))) :
    p.entering k t r S c labels x y fallback z i ≠ y z j := by
  have h := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.2
  intro e
  have atStart := (h.entries i).start
  rw [e] at atStart
  exact (h.extras j).not_before (Nat.zero_le _) atStart
end

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def fixedLabel (i : Fixed c) := (labels i.1).getD fallback

theorem fixed_time (i : Fixed c) :
    4*i.1.val ≤ (p.fixedPoint k t r c x i).start ∧
      (p.fixedPoint k t r c x i).start < 4*(i.1.val+1) := by
  simp only [fixedPoint,Rank.incomingInterval]
  have := ((compulsory c i.1).getD 0).isLt
  omega

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem fixed_eq (i : Fixed c) :
    labels i.1 = some (fixedLabel c labels fallback i) := by
  have fit := (ok.fits i.1).2
  unfold fixedLabel
  cases h : labels i.1 with
  | some l => rfl
  | none =>
    rw [h,Option.map_none] at fit
    have small := i.2.isLt
    have bound : must (compulsory c i.1) = 0 := by rw [← fit]; rfl
    omega

theorem entry_causal (i : Entries t)
    (labels' : Fin 11 → Option (Fin q)) (y' : (z : Fin 11) → Naming q t c z)
    (v' : Fin q → Donor.Tape45 (Event.width k)) (ok' : p.Active k t r S c labels' x y' v')
    (extra : ∀ a : Extras t c,
      (p.extraPoint k t r c x a).start < (p.entryPoint k t r c x i).start →
      extraLabel t c y a = extraLabel t c y' a)
    (forced : ∀ a : Fixed c,
      (p.fixedPoint k t r c x a).start < (p.entryPoint k t r c x i).start →
      fixedLabel c labels fallback a = fixedLabel c labels' fallback a) :
    p.entryLabel k t r S c labels x y fallback i =
      p.entryLabel k t r S c labels' x y' fallback i := by
  apply p.entry_prefix k t r S c labels x y labels' y' fallback i
  intro z hz
  have start : (p.entryPoint k t r c x i).start = 4*i.1.val := rfl
  constructor
  · by_cases h : compulsory c z = none
    · have no : ∀ a : Option (Fin q), ∀ f : Fin q → Fin 4, a.map f = compulsory c z →
          a = none := by
        intro a f ha
        rw [h] at ha
        cases a with
        | none => rfl
        | some _ => contradiction
      exact (no _ _ (ok.fits z).2).trans (no _ _ (ok'.fits z).2).symm
    have one : must (compulsory c z) = 1 := by
      cases e : compulsory c z with
      | none => exact (h e).elim
      | some _ => rfl
    let a : Fixed c := ⟨z,⟨0,by omega⟩⟩
    have time := (p.fixed_time k t r c x a).2
    have first := forced a (by rw [start]; change _ < 4*(z.val+1) at time; omega)
    exact (p.fixed_eq k t r S c labels x y fallback v ok a).trans
      ((congrArg some first).trans (p.fixed_eq k t r S c labels' x y' fallback v' ok' a).symm)
  funext j
  have time := (p.extra_time k t r c x ⟨z,j⟩).2
  exact extra ⟨z,j⟩ (by rw [start]; change _ < 4*(z.val+1) at time; omega)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
