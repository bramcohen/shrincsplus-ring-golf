import Uniform2752LargeFirstReadRoster
import Uniform2752LargeFirstReadIntervals

/-! Index the three types of run by their block and draw. These
types and the resulting intervals are independent of tape labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

abbrev Entries (t : Timeline) := Σ z : Fin 11, Fin (t.state z.castSucc).1.val
abbrev Extras (t : Timeline) (c : Change) :=
  Σ z : Fin 11, Fin ((t.arrivals z).val - must (compulsory c z))
abbrev Fixed (c : Change) := Σ z : Fin 11, Fin (must (compulsory c z))

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)

def extraLabel (i : Extras t c) := y i.1 i.2

theorem extra_inj : Function.Injective (extraLabel (q := q) t c) := by
  intro u v h
  exact funext fun z => funext fun i => congrFun h ⟨z,i⟩

def entryLabel (fallback : Fin q) (i : Entries t) :=
  let C := p.roster k t r S c labels x y i.1.val
  if h : C.card = (t.state i.1.castSucc).1.val then
    (Ordering.listing C h).choose i.2
  else fallback

theorem entry_prefix (labels' : Fin 11 → Option (Fin q))
    (y' : (z : Fin 11) → Naming q t c z) (fallback : Fin q) (i : Entries t)
    (same : ∀ z : Fin 11, z.val < i.1.val → labels z = labels' z ∧ y z = y' z) :
    p.entryLabel k t r S c labels x y fallback i =
      p.entryLabel k t r S c labels' x y' fallback i := by
  exact congrArg (fun C : Finset (Fin q) =>
    if h : C.card = (t.state i.1.castSucc).1.val then
      (Ordering.listing C h).choose i.2 else fallback)
    (p.roster_prefix k t r S c labels x y labels' y' _ same)

def entryPoint (i : Entries t) :=
  Rank.entryInterval (Event.path k r) (4*i.1.val)
    (Rank.entryEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

def extraTurn (i : Extras t c) := ((x i.1).2.2.1 i.2).1.val.val

def extraPoint (i : Extras t c) :=
  Rank.incomingInterval (Event.path k r) (4*i.1.val) (p.extraTurn k t c x i)
    (Rank.extraEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2) false

def fixedPoint (i : Fixed c) :=
  Rank.incomingInterval (Event.path k r) (4*i.1.val) ((compulsory c i.1).getD 0).val
    (Rank.fixedEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2) true

theorem extra_time (i : Extras t c) :
    4*i.1.val ≤ (p.extraPoint k t r c x i).start ∧
      (p.extraPoint k t r c x i).start < 4*(i.1.val+1) := by
  change 4*i.1.val ≤ 4*i.1.val + p.extraTurn k t c x i ∧
    4*i.1.val + p.extraTurn k t c x i < 4*(i.1.val+1)
  unfold extraTurn
  have := ((x i.1).2.2.1 i.2).1.val.isLt
  omega

#print axioms entry_prefix
#print axioms extra_inj
#print axioms extra_time
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
