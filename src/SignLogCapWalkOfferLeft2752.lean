import SignLogCapWalkPay2752
import SignLogCapWalkPotential2752

/-! The callback budget premises of `paid_edge` read off the remaining
allowance `left H x`. See docs/reduction/LogCapOwnerMeter2752.md, section
"Offers and termination".

`Holds H a x` says the Budget `a` is exactly `left H x`, componentwise.
When the tally's debit and PAD agree with the machine words, `a.offers`
is the debit and `credit s ≤ a.ordinary`, as `paid_edge` requires. A
continuing offer moves the tally to `x` with the new debit and PAD and
56 more prepaid, and `afterOffer a s v` holds for it exactly.

Hypotheses: none. The agreement of the tally with the words is a
premise of each lemma. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogHeads.Bucket.Site.ChildInsert
open Signer.Scan.Stores.OwnerOffer (count)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- `a` is the remaining allowance of the tally `x`, componentwise. -/
def Holds (H : Nat) (a : Budget) (x : Tally) : Prop :=
  a.pairs = (left H x).pairs ∧ a.menus = (left H x).menus ∧
    a.offers = (left H x).offers ∧ a.ordinary = (left H x).ordinary

variable {H : Nat} {a : Budget} {x : Tally} {s t : MachineState} {v : BitVec 256}

theorem holds_left (H : Nat) (x : Tally) : Holds H (left H x) x :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The initial account is the walk's `budget`. -/
theorem holds_initial (H : Nat) : Holds H (budget H) (initial H) :=
  ⟨(initial_pairs H).symm,(initial_menus H).symm,(initial_offers H).symm,
    (initial_ordinary H).symm⟩

theorem offer_balance (hold : Holds H a x) (cnt : x.cnt = (count s).toNat) :
    a.offers = (count s).toNat := by
  rw [hold.2.2.1, ← cnt]
  rfl

theorem offer_room (hold : Holds H a x) (cnt : x.cnt = (count s).toNat)
    (padEq : x.pad = pad s) : credit s ≤ a.ordinary := by
  rw [hold.2.2.2]
  simp only [left, credit]
  omega

/-- After a continuing offer the new allowance is exactly that of the
tally with the new debit and PAD and 56 more prepaid. -/
theorem offer_after (hold : Holds H a x) (cnt : x.cnt = (count s).toNat)
    (padEq : x.pad = pad s)
    (next : (count t).toNat + 1 = (count s).toNat)
    (paid : offerCost s v + 56 + credit t = credit s) :
    Holds H (afterOffer a s v)
      {x with cnt := (count t).toNat, pad := pad t, pre := x.pre + 56} := by
  obtain ⟨hp,hm,ho,hw⟩ := hold
  unfold credit at paid
  simp only [Holds, afterOffer, left, Tally.control] at hp hm ho hw ⊢
  generalize (count s).toNat = cs at *
  generalize (count t).toNat = ct at *
  generalize pad s = ps at *
  generalize pad t = pt at *
  generalize offerCost s v = oc at *
  subst cnt padEq
  exact ⟨hp, hm, by omega, by omega⟩

/-- A charged event spends into the next tally's allowance. -/
theorem holds_spend {y : Tally} {cost : Budget} (hold : Holds H a x)
    (spend : Spend (left H x) cost (left H y)) : Spend a cost (left H y) := by
  obtain ⟨hp,hm,ho,hw⟩ := hold
  obtain ⟨sp,sm,so,sw⟩ := spend
  exact ⟨by omega, by omega, by omega, by omega⟩

#print axioms holds_left
#print axioms holds_initial
#print axioms offer_balance
#print axioms offer_room
#print axioms offer_after
#print axioms holds_spend
end Alias29.U2752.LogCap.OwnerWalk
