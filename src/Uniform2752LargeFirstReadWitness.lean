import Uniform2752LargeFirstReadActive

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh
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

#print axioms entry_witness
#print axioms extra_witness
#print axioms fixed_witness
#print axioms entry_extra_ne
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
