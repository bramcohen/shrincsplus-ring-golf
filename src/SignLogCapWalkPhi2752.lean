import SignLogCapWalkPay2752

/-! The pinned remaining-allowance potential of the owner walk. See
docs/reduction/Carbon3OwnerWalkLive.md, section 2.1 (pinned table).

`Sums` holds the usage totals of the ghost account and the callback
words: internal and tip productions, partner tests, twin probes,
indexed attempts, the remaining debit and PAD. `phi H x r` is the
ordinary cycles still owed with phase reserve `r`. `OK H x r b` says
the Budget `b` covers them, with the pair, menu and offer allowances
exactly what is left. `least H x r` is the smallest such Budget, so
every edge can pass to it.

The ticket lemmas turn one cut of the walk into a `Spend` and the
next `OK`, given the usage change and one inequality in `phi`. The
offer lemma is the continuing callback of `paid_edge`: the 56 cycles
left by the debit pay the root reserve.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogHeads.Bucket.Site.ChildInsert
open Signer.Scan.Stores.OwnerOffer (count)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- The phase of a cut, as used by the reserve table. -/
inductive Phase where
  | rootFresh | rootPending | atOffer | rootBack | back | seek | tip | scan | down | pair
  deriving DecidableEq

/-- The pinned phase reserve at active depth `m`. -/
def reserve (H m : Nat) : Phase → Nat
  | .rootFresh => 64*H
  | .rootPending => 64*H + 38
  | .atOffer => 64*H
  | .rootBack => 64*H + 34
  | .back => 64*(H-m) + 42
  | .seek => 64*(H-m) + 51
  | .tip => 64*(H-m) + 45
  | .scan => 64*(H-m) + 36
  | .down => 64*(H-m) + 18
  | .pair => 64*(H-m) + 18

structure Sums where
  int : Nat
  tip : Nat
  q : Nat
  tw : Nat
  idx : Nat
  cnt : Nat
  pad : Nat

def phi (H : Nat) (x : Sums) (r : Nat) : Nat :=
  4*(testsQ H - x.q) + 7*(probesT H - x.tw) + 2560*(24500 - x.idx) +
    700*(slotsF H - (x.int + x.tip)) + 2630*(tipsL H - x.tip) +
    206*x.cnt + 65536*(14 - x.pad) + r

def OK (H : Nat) (x : Sums) (r : Nat) (b : Budget) : Prop :=
  b.pairs = (slotsF H - tipsL H) - x.int ∧ b.menus = tipsL H - x.tip ∧
    b.offers = x.cnt ∧ phi H x r ≤ b.ordinary

def least (H : Nat) (x : Sums) (r : Nat) : Budget :=
  ⟨(slotsF H - tipsL H) - x.int, tipsL H - x.tip, x.cnt, phi H x r⟩

theorem ok_least (H : Nat) (x : Sums) (r : Nat) : OK H x r (least H x r) :=
  ⟨rfl, rfl, rfl, le_rfl⟩

variable {H : Nat} {x y : Sums} {r r' n : Nat} {b : Budget}

/-- A plain window: no production, no offer. -/
theorem spend_plain (ok : OK H x r b) (int : y.int = x.int) (tip : y.tip = x.tip)
    (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.plain.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega

theorem spend_same (ok : OK H x r b) (same : y = x) (pay : n + r' ≤ r) :
    Spend b (Ticket.plain.fee n) (least H y r') := by
  subst y
  exact spend_plain ok rfl rfl rfl (by unfold phi; omega)

/-- A pair window: one internal production. -/
theorem spend_pair (ok : OK H x r b) (int : y.int = x.int + 1)
    (room : y.int ≤ slotsF H - tipsL H) (tip : y.tip = x.tip)
    (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.pair.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega

/-- A menu window: one tip production. -/
theorem spend_menu (ok : OK H x r b) (int : y.int = x.int) (tip : y.tip = x.tip + 1)
    (room : y.tip ≤ tipsL H) (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.menu.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega

/-- Budget OK at the offer cut gives the `paid_edge` premises. -/
theorem offer_premises {s : MachineState} (ok : OK H x r b)
    (cnt : x.cnt = (count s).toNat) (padEq : x.pad = pad s) :
    b.offers = (count s).toNat ∧ credit s ≤ b.ordinary := by
  obtain ⟨_, _, ho, hw⟩ := ok
  refine ⟨ho.trans cnt, ?_⟩
  unfold phi at hw
  unfold credit
  omega

/-- The continuing callback: after `paid_edge` the budget is `OK` at
the new debit and PAD with the reserve raised by at most 56. -/
theorem offer_resume {s t : MachineState} {v : BitVec 256} (ok : OK H x r b)
    (cnt : x.cnt = (count s).toNat) (padEq : x.pad = pad s)
    (int : y.int = x.int) (tip : y.tip = x.tip) (q : y.q = x.q) (tw : y.tw = x.tw)
    (idx : y.idx = x.idx) (cnt' : y.cnt = (count t).toNat) (pad' : y.pad = pad t)
    (next : (count t).toNat + 1 = (count s).toNat)
    (paid : offerCost s v + 56 + credit t = credit s) (raise : r' ≤ r + 56) :
    OK H y r' (afterOffer b s v) := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  unfold credit at paid
  simp only [OK, afterOffer, phi] at hw ⊢
  generalize (count s).toNat = cs at *
  generalize (count t).toNat = ct at *
  generalize pad s = ps at *
  generalize pad t = pt at *
  generalize offerCost s v = oc at *
  exact ⟨by rw [hp, int], by rw [hm, tip], by omega, by omega⟩

#print axioms ok_least
#print axioms spend_plain
#print axioms spend_pair
#print axioms spend_menu
#print axioms offer_premises
#print axioms offer_resume
end Alias29.U2752.LogCap.OwnerWalk
