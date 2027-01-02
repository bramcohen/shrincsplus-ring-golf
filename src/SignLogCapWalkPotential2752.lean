import SignLogCapWalkTicket2752

/-! The remaining owner-walk allowance as a function of what the walk
has used so far. See docs/reduction/LogCapOwnerMeter2752.md, sections
"Cost of the physical transitions" and "Offers and termination".

A `Tally` counts the charged events of a finite prefix: requests,
scan segments, productions (internal and tip), partner tests, twin
probes, indexed attempts, fixed extra work, and the callback state
(remaining debit `cnt`, PAD `pad`, and the 56 prepaid by a continuing
offer for the next root orientation). `left H x` is the Budget that
remains. It equals `budget H` before the first step (the `initial_*` lemmas).
Each charged event spends its ticket from `left H x` and leaves
exactly `left H y` (the `spend_*` lemmas), provided the tally after the
event is still `Ok`.

This module is pure arithmetic. The bounds in `Ok` (requests at most
productions plus H, scans at most twice productions plus H, and the
capacity bounds) are the physical invariant's business. The walk
carries them at every cut.

Hypotheses: none. Every lemma takes `Ok H y` and the event's shape. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open LogHeads.Bucket.Site.ChildInsert
set_option autoImplicit false
set_option maxRecDepth 18000

/-- The charged events of a finite prefix of the owner walk. -/
structure Tally where
  req : Nat
  scans : Nat
  prod : Nat
  tips : Nat
  tests : Nat
  probes : Nat
  idx : Nat
  misc : Nat
  cnt : Nat
  pad : Nat
  pre : Nat

/-- The fixed-window work charged against `764 F`. -/
def Tally.control (x : Tally) : Nat :=
  100*x.req + 100*x.scans + 200*x.prod + 67*x.idx + x.misc

/-- The remaining allowance. -/
def left (H : Nat) (x : Tally) : Budget :=
  ⟨(slotsF H - tipsL H) - (x.prod - x.tips), tipsL H - x.tips, x.cnt,
    4*(testsQ H - x.tests) + 7*(probesT H - x.probes) + 2560*(24500 - x.idx) +
    (764*slotsF H - x.control) + 2630*(tipsL H - x.tips) +
    206*x.cnt + 65536*(14 - x.pad) + x.pre⟩

/-- The invariant bounds on a tally. -/
structure Ok (H : Nat) (x : Tally) : Prop where
  tips : x.tips ≤ x.prod
  slots : x.prod ≤ slotsF H
  tipRoom : x.tips ≤ tipsL H
  inner : x.prod - x.tips ≤ slotsF H - tipsL H
  tests : x.tests ≤ testsQ H
  probes : x.probes ≤ probesT H
  idx : x.idx ≤ 24500
  control : x.control ≤ 764*slotsF H
  pad : x.pad ≤ 14

def initial (H : Nat) : Tally := ⟨0,0,0,0,0,0,0,0,1150000,0,0⟩

theorem initial_pairs (H : Nat) : (left H (initial H)).pairs = (budget H).pairs := by
  simp only [left, initial, budget]; omega

theorem initial_menus (H : Nat) : (left H (initial H)).menus = (budget H).menus := by
  simp only [left, initial, budget]; omega

theorem initial_offers (H : Nat) : (left H (initial H)).offers = (budget H).offers := by
  simp only [left, initial, budget]

theorem initial_ordinary (H : Nat) : (left H (initial H)).ordinary = (budget H).ordinary := by
  simp only [left, initial, budget, Tally.control]; omega

theorem ok_initial (H : Nat) (_tips : tipsL H ≤ slotsF H) : Ok H (initial H) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [initial, Tally.control] <;> omega

variable {H : Nat} {x y : Tally}

/-- `Ok` gives the control bound at the old tally too when it only grows. -/
theorem control_mono (le : x.control ≤ y.control) (ok : Ok H y) :
    x.control ≤ 764*slotsF H := Nat.le_trans le ok.control

/-- A request: one fresh descent, seek or terminal full test. -/
theorem spend_request (ok : Ok H y) (eq : y = {x with req := x.req + 1}) :
    Spend (left H x) (Ticket.plain.fee 100) (left H y) := by
  subst eq
  have c := ok.control
  simp only [Tally.control] at c
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- A scan segment: entry, range setup, dispatch and the exit. -/
theorem spend_scan (ok : Ok H y) (eq : y = {x with scans := x.scans + 1}) :
    Spend (left H x) (Ticket.plain.fee 100) (left H y) := by
  subst eq
  have c := ok.control
  simp only [Tally.control] at c
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- `k` partner tests at four ordinary each. -/
theorem spend_tests (k : Nat) (ok : Ok H y) (eq : y = {x with tests := x.tests + k}) :
    Spend (left H x) (Ticket.plain.fee (4*k)) (left H y) := by
  subst eq
  have t := ok.tests
  simp only at t
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- `k` twin probes at seven ordinary each. -/
theorem spend_probes (k : Nat) (ok : Ok H y) (eq : y = {x with probes := x.probes + k}) :
    Spend (left H x) (Ticket.plain.fee (7*k)) (left H y) := by
  subst eq
  have t := ok.probes
  simp only at t
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- An internal production: one pair hash and 200 ordinary. -/
theorem spend_pair (ok : Ok H y) (eq : y = {x with prod := x.prod + 1})
    (inner : x.tips ≤ x.prod) :
    Spend (left H x) (Ticket.pair.fee 200) (left H y) := by
  subst eq
  have c := ok.control
  have i := ok.inner
  simp only [Tally.control] at c i
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- A tip production: one menu (49 blocks) and `2630 + 200` ordinary. -/
theorem spend_menu (ok : Ok H y)
    (eq : y = {x with prod := x.prod + 1, tips := x.tips + 1}) :
    Spend (left H x) (Ticket.menu.fee (2630 + 200)) (left H y) := by
  subst eq
  have c := ok.control
  have t := ok.tipRoom
  simp only [Tally.control] at c t
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- An indexed attempt with `v ≤ 256` unequal visits: 10 per visit plus 67 fixed. -/
theorem spend_indexed (v : Nat) (visits : v ≤ 256) (ok : Ok H y)
    (eq : y = {x with idx := x.idx + 1}) :
    Spend (left H x) (Ticket.plain.fee (10*v + 67)) (left H y) := by
  subst eq
  have c := ok.control
  have i := ok.idx
  simp only [Tally.control] at c i
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- `m` ordinary of fixed extra work (entry, terminal miss, empty debit test). -/
theorem spend_misc (m : Nat) (ok : Ok H y) (eq : y = {x with misc := x.misc + m}) :
    Spend (left H x) (Ticket.plain.fee m) (left H y) := by
  subst eq
  have c := ok.control
  simp only [Tally.control] at c
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

/-- The prepaid 56 of a continuing offer pays the next root orientation. -/
theorem spend_prepaid (m : Nat) (le : m ≤ x.pre) (eq : y = {x with pre := x.pre - m}) :
    Spend (left H x) (Ticket.plain.fee m) (left H y) := by
  subst eq
  constructor <;> simp only [left, Ticket.fee, Tally.control] <;> omega

#print axioms initial_pairs
#print axioms initial_menus
#print axioms initial_offers
#print axioms initial_ordinary
#print axioms ok_initial
#print axioms spend_request
#print axioms spend_scan
#print axioms spend_tests
#print axioms spend_probes
#print axioms spend_pair
#print axioms spend_menu
#print axioms spend_indexed
#print axioms spend_misc
#print axioms spend_prepaid
end Alias29.U2752.LogCap.OwnerWalk
