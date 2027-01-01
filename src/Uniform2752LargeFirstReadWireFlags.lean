import Uniform2752LargeFirstReadWireReserve
import Uniform2752LargeFirstReadReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board

variable {h : ℕ} {N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (p : Tariff) (j : ℕ) (t : Timeline) (δ : Fin h → Shift) (r : Ticket)
    (M : Fin 11 → Miss) (c : Change) (x : p.History 1 t c) (date : N → ℕ)
    (e : ℕ) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ)
    (b : Bool) (R : ℕ)
local notation "U" => paidDates j M c
local notation "w" => Event.path 1 r
local notation "P" => firstPlan 29 R
local notation "ys" => bundles P D d
local notation "A" => pool w U j T
local notation "X" => Board t c (Markers ys) (Keys A) N h
local notation "loc" => locations x (marked (D := ys) w j) (pointOf (B := A)) (guardSource w δ) date r
local notation "weights" => density w j T (tenPrices e j b)
local notation "coveredAt" => coversRate 1 29 p j t δ r M c x date e T D d b R weights

open Retained

theorem arrival_limit (eqp : p = Recorded.price e j b) (spec : TransportSpec e j b)
    (z : Fin 11) (g : Fin 8) (s : ℕ) (lo : 6 ≤ s) (a : 4*z.val ≤ s) (hi : s < 4*(z.val+1)) :
    wireBill e j b s z.val (2*(g.val/2)+1) false ≤ (((p.rates 1).law z).price g : ℚ) := by
  have block : s/4 = z.val := by omega
  have top : s < 44 := by omega
  have h := spec.arrival s lo top (group g)
  rw [block,← eqp] at h
  refine h.trans ?_
  let i : Fin 4 := ⟨s-4*z.val,by omega⟩
  have date_eq : Front.slot z i = s := by change 4*z.val+(s-4*z.val) = s; omega
  have bound := p.price_le z g i
  rw [date_eq] at bound
  change (p.arrive (group g) s : ℚ) / 32 ≤ (p.blockPrice z g : ℚ)
  rw [div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast bound

theorem wire_guard (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (eqp : p = Recorded.price e j b) (spec : TransportSpec e j b)
    (ok : passing j t M) (i : Fin h) :
    coveredAt (sink (.inl i)) (p.terminalRate t) := by
  refine wire_reserve p j t δ r M c x date e T D d b R en valid (sink (.inl i))
    rfl (by change 44 ≤ 45; decide) (fun _ => rfl) 11
    (if 4 ≤ (t.state (Fin.last 11)).2.val then 7 else 3)
    (fun _ hs le => included_guard ok hs le) _ ?_
  have h := spec.guard (decide (4 ≤ (t.state (Fin.last 11)).2.val))
  rw [← eqp] at h
  simp only [decide_eq_true_eq] at h
  exact h

theorem wire_arrival (en : ∀ xs ∈ D, Enumerated xs) (valid : validDates date b j)
    (eqp : p = Recorded.price e j b) (spec : TransportSpec e j b)
    (ok : passing j t M) (active : ready r x) (u : Extras t c) :
    coveredAt (sink (.inr (.inl (.inr (.inl u)))))
      (((p.rates 1).law u.1).price (t.state u.1.castSucc).2) := by
  obtain ⟨lo,hi⟩ := p.extra_time 1 t r c x u
  refine wire_reserve p j t δ r M c x date e T D d b R en valid
    (sink (.inr (.inl (.inr (.inl u))))) rfl ?_ (by intro h; cases h)
    u.1.val (2*((t.state u.1.castSucc).2.val/2)+1)
    (fun _ hs le => included_arrival ok hs le u.1) _ ?_
  · change (p.extraPoint 1 t r c x u).start ≤ 45
    omega
  exact arrival_limit p j e b eqp spec u.1 _ _ (active u) lo hi

#print axioms arrival_limit
#print axioms wire_guard
#print axioms wire_arrival
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
