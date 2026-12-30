import Uniform2752LargeFirstAlphabet
import Uniform2752LargeFirstGuard
import Uniform2752LargeFirstSchedule
import Uniform2752MarkedArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

/-- The four flag rows of arrival prices use units of 1/32.
Miss costs and front masses have denominators 2^88 and 2^224. -/
structure Tariff where
  arrive : Fin 4 → ℕ → ℕ
  price : ℕ → ℕ
  guard : Bool → ℕ
  front : Fin 7 → ℕ

namespace Tariff

def support (k : Fin 3) (z : Fin 11) : Miss :=
  univ.filter fun a => 11 ≤ 4 + k.val + Front.slot z a

def group (f : Fin 8) : Fin 4 := ⟨f.val / 2, by omega⟩

def blockPrice (t : Tariff) (z : Fin 11) (f : Fin 8) :=
  (univ.sup (fun a : Fin 4 => t.arrive (group f) (Front.slot z a)) + 31) / 32

theorem price_le (t : Tariff) (z : Fin 11) (f : Fin 8) (a : Fin 4) :
    t.arrive (group f) (Front.slot z a) ≤ 32 * t.blockPrice z f := by
  have h := le_sup (s := univ) (f := fun x : Fin 4 => t.arrive (group f) (Front.slot z x))
    (mem_univ a)
  unfold blockPrice
  omega

theorem support_iff (k : Fin 3) (z : Fin 11) (a : Fin 4) :
    a ∈ support k z ↔ 1024 < 2^(4+k.val) * 2^(Front.slot z a) := by
  rw [support,mem_filter,← pow_add]
  change (_ ∧ _) ↔ (2:ℕ)^10 < _
  rw [pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

def initial (t : Tariff) : Front where
  zero := (t.front 0 : ℚ) / 2^224
  mass i := (t.front i.succ : ℚ) / 2^224
  zero0 := by positivity
  mass0 _ := by positivity

def rates (t : Tariff) (k : Fin 3) : Rates where
  law z := Rank.table z (support k z) (t.blockPrice z)
  price i := (t.price i : ℚ) / 2^88
  nonneg _ := by positivity
  guard d c := UnionLaw.guardPrice UnionLaw.guardCounts c.val (t.guard d)

theorem realized (t : Tariff) (k : Fin 3) (z : Fin 11) :
    Rank.realized (Rank.alphabet z) ((t.rates k).law z) :=
  Rank.table_realized z _ _

theorem guard0 (t : Tariff) (k : Fin 3) (d : Bool) (c : Fin 34) :
    0 ≤ (t.rates k).guard d c := UnionLaw.guardPrice0 ..

end Tariff

namespace Tariff
open Ordering

theorem feasible {q : ℕ} (L : Law) (i j : FirstState) (m : Fin 15)
    (C : ℕ → Finset (Fin q)) (f : Option (Fin q))
    (hf : ∀ l, f = some l → l ∈ freshSet C)
    (hs : ∀ l ∈ freshSet C, turn C l ∈ L.support)
    (hm : m.val = (freshSet C).card)
    (bal : j.1.val ≤ i.1.val + m.val) :
    L.feasible (f.map (turn C)) i j m := by
  have empty (h : L.support = ∅) : m.val = 0 := by
    rw [hm,card_eq_zero]
    refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
    exact notMem_empty _ (h ▸ hs l hl : turn C l ∈ (∅ : Miss))
  cases f with
  | none => exact ⟨Nat.zero_le _,bal,by simp,empty⟩
  | some l =>
    have mem := hf l rfl
    refine ⟨?_,bal,?_,empty⟩
    · rw [hm]
      exact card_pos.mpr ⟨l,mem⟩
    · intro a eq
      exact Option.some.inj eq ▸ hs l mem

end Tariff

namespace Tariff
open Ordering Contacts Paths Batch SweepMatrix MiddleBand
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

attribute [local irreducible] Finset.univ

theorem supported (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (l : Fin q) (hl : l ∈ freshSet (SweepMatrix.active k a r z)) :
    turn (SweepMatrix.active k a r z) l ∈ support k z := by
  let i := turn (SweepMatrix.active k a r z) l
  have en : l ∈ SweepMatrix.active k a r z (i.val+1) := (at_turn hl).1
  have ne : l ∉ SweepMatrix.active k a r z i.val := (at_turn hl).2
  have hit : a l ∈ arrival k r (Front.slot z i) := by
    simp only [SweepMatrix.active,centralLabels,mem_filter,mem_univ,true_and,← Nat.add_assoc] at en ne
    simp only [arrival,mem_filter,mem_univ,true_and]
    exact ⟨ne,en⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change 11 ≤ 4+k.val+Front.slot z i
  by_contra small
  rw [arrival_empty _ _ _ (by omega)] at hit
  exact notMem_empty _ hit

theorem tape_feasible (p : Tariff) (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) (z : Fin 11)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (SweepMatrix.active k a r z)) :
    ((p.rates k).law z).feasible (f.map (turn (SweepMatrix.active k a r z)))
      ((tapeRecord k a r j).state z.castSucc) ((tapeRecord k a r j).state z.succ)
      ((tapeRecord k a r j).arrivals z) := by
  have cnt (x : Fin 12) : ((tapeRecord k a r j).state x).1.val = boundaryCount k a r x :=
    Nat.mod_eq_of_lt (boundary_limit k a r h x)
  have bound : arrivals11 (MiddleBand.physical k q) a r z < 15 :=
    lt_of_not_ge fun bad => h (.inr (.inr (.inr ⟨z,bad⟩)))
  have arr : ((tapeRecord k a r j).arrivals z).val =
      arrivals11 (MiddleBand.physical k q) a r z := Nat.mod_eq_of_lt bound
  refine feasible _ _ _ _ _ f hf (supported k a r z) ?_ ?_
  · exact arr.trans (arrivals11_eq k a r z)
  · rw [cnt,cnt,arr,boundary_start,boundary_end,count_balance]
    exact Nat.le_add_right _ _

end Tariff

namespace Tariff

def row (p : Tariff) (k : Fin 3) (q e j : ℕ) (hj : j < 36) :=
  (((p.rates k).inputs p.initial j).makeRow k j (past (fourth k q) e) e hj)

def covers {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) :=
  ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    avg (fun x => Start.fiber (Start.unpackTicket k) (Event.owner k x) S
      (fun a => Start.fee P k e j b t a x)) ≤
      (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t

theorem quoted {k : Fin 3} {q : ℕ} {J : Finset ℕ} (R : Rate) (cap : ℕ → ℕ → Bool → ℚ)
    (price : ℕ → ℕ → Bool → Tariff) (valid : ∀ j ∈ J, j < 36)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j ∈ J,
      ∀ b, FirstCover.supported k j b →
        (price e j b).covers (firstPlan q (R e j b)) k e j b)
    (budget : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j, ∀ hj : j ∈ J,
      ∀ b, FirstCover.supported k j b →
        ((price e j b).row k q e j (valid j hj)).directedCost k q e ≤ cap e j b) :
    Quoted k q J R cap := by
  intro e he j hj b hb
  let p := price e j b
  refine ⟨p.row k q e j (valid j hj),?_,budget e he j hj b hb⟩
  exact scheduled_contact _ b he (valid j hj) (p.realized k) p.initial
    (p.guard0 k) (physical e he j hj b hb)

end Tariff

#print axioms Tariff.price_le
#print axioms Tariff.support_iff
#print axioms Tariff.tape_feasible
#print axioms Tariff.quoted
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
