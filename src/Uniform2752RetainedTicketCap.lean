import Uniform2752LargeFirstTicketRecords
import Uniform2752RetainedConcrete

/-! RetainedContact2752 §§1–3. Reassemble a normal bill and the two
exit bills. The records for an exit carry half of the front price.
The label assignment and the counting bound are fields of Records. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts
open FirstCover.UnionLaw FirstCover.Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {q : ℕ}

structure Assigned (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ)
    (k : Fin 3) (j : ℕ) (b : Bool) (t : FirstCover.Timeline) (S : Finset (Fin q))
    (n : Fin 5) (δ : Fin n.val → Shift) (r : Ticket) where
  normal : Tariff.Records p k q j t n.val r .normal p.initial.zero
  exits : ∀ (a : Fin 6) (exit : Bool), Tariff.Records p k q j t n.val r
    (Physical.exitChange k j r a exit) (p.initial.mass a / 2)
  zero : ∀ v M, Tariff.tagWeight P k j t S K (termList K q z u d) δ
    (FirstCover.routes.filter fun xs => FirstCover.triple xs = b) 0 r v M = normal.grouped v M
  near : ∀ (a : Fin 6) v M, Tariff.tagWeight P k j t S K (termList K q z u d) δ
    (FirstCover.routes.filter fun xs => FirstCover.triple xs = b) (a.val+1) r v M =
      ∑ e, (exits a e).grouped v M

theorem physical_of_assigned (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ)
    (k : Fin 3) (e j : ℕ) (b : Bool)
    (h : ∀ t, FirstCover.admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∀ r : Ticket,
        Assigned p P K z u d k j b t S n δ r) :
    (spec p P K z u d).physicalCap k e j b := by
  intro t ht S hs n δ
  change FirstCover.Timeline at t
  change Fin n.val → UnionLaw.Shift at δ
  let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
  let T := termList K q z u d
  let F := Tariff.routeAt P k j t S K T δ
  let bill := fun (r : Ticket) (c : Change) =>
    ∑ x, p.shiftCost k q j t n.val (Event.path k r) c x
  constructor
  · intro r
    let A := h t ht S hs n δ r
    change Front.ageBill D FirstCover.nearTag F 0 r ≤ p.initial.zero * bill r .normal
    unfold F
    refine le_trans (Tariff.age_mass P k j t S K T δ D 0 r).le ?_
    have eq : Tariff.tagWeight P k j t S K T δ D 0 r = A.normal.grouped :=
      funext fun v => funext (A.zero v)
    rw [eq]
    exact A.normal.bound p.initial.zero0
  · intro a r
    let A := h t ht S hs n δ r
    change Front.ageBill D FirstCover.nearTag F (a.val+1) r ≤
      p.initial.mass a * avg (fun exit => bill r (Physical.exitChange k j r a exit))
    unfold F
    refine le_trans (Tariff.age_mass P k j t S K T δ D (a.val+1) r).le ?_
    have eq : Tariff.ticketMass k q r (Tariff.tagWeight P k j t S K T δ D (a.val+1) r) =
        ∑ exit, Tariff.ticketMass k q r (A.exits a exit).grouped := by
      unfold Tariff.ticketMass
      rw [sum_comm (s := (univ : Finset Bool))]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm (s := (univ : Finset Bool))]
      refine sum_congr rfl fun M _ => ?_
      rw [A.near a v M,sum_mul]
    rw [eq,sum_div]
    refine le_trans (sum_le_sum fun exit _ =>
      (A.exits a exit).bound (div_nonneg (p.initial.mass0 a) (by norm_num))) ?_
    unfold avg bill
    rw [← mul_sum,Fintype.card_bool,Nat.cast_ofNat]
    exact le_of_eq (by ring)

#print axioms physical_of_assigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
