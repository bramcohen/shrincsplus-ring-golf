import Uniform2752LargeFirstReadTripleAge
import Uniform2752LargeFirstReadWireAccount
import Uniform2752LargeFirstReadAccountCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks Retained
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board

structure Funding (p : Tariff) (K : Consts) (T : ℕ → Terms) (e j : ℕ) (b : Bool) (R : ℕ) : Prop where
  early : j < 36
  tariff : p = Recorded.price e j b
  rate : R = Recorded.firstRate e j b
  transport : TransportSpec e j b
  unit : (p.rates 1).price j = 1
  zero : ((upperRef 29 R (5-j) b Q29.K).getD 0 0 : ℚ) / SCALE ≤ p.initial.zero
  mass : ∀ d : Fin 6,
    ((upperRef 29 R (5-j) b Q29.K).getD (d.val+1) 0 : ℚ) / SCALE ≤ p.initial.mass d
  menu : ∀ (w : Path) (s : ℕ), s ≠ j → s < 44 →
    pointMenu w j s K (T s) (Recorded.spot e j b)
      (density w j T (tenPrices e j b) s) ((p.rates 1).price s)

variable {h : ℕ} {p : Tariff} {K : Consts} {T : ℕ → Terms} {e j : ℕ} {b : Bool} {R : ℕ}
    (fund : Funding p K T e j b R) (t : Timeline) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (en : ∀ xs ∈ D, Enumerated xs)
    (branch : ∀ xs ∈ D, xs ∈ triples ↔ b = true)
local notation "w" => Event.path 1 r
local notation "P" => firstPlan 29 R

include fund en branch in
theorem funded_zero :
    accounts P p 1 j t K T δ D r e .normal (fun n : Empty => n.elim)
      p.initial.zero 0 1 := by
  intro x M ok fit active _
  refine wire_account p j t δ r M .normal x (fun n : Empty => n.elim) e K T D 0 b R
    fund.early fund.tariff fund.rate fund.transport ok fit active 1 p.initial.zero p.initial.zero
    zero_le_one p.initial.zero0 ?_ en branch (by decide) fund.zero (fun n => n.elim) ?_
  · rw [fixed_card]
    simp
  intro s hs
  obtain ⟨mem,ne,_⟩ := mem_filter.mp (mem_filter.mp hs).1
  exact fund.menu w s ne (mem_range.mp mem)

include fund en branch in
theorem funded_exit (d : Fin 6) (exit : Bool) :
    accounts P p 1 j t K T δ D r e (nearChange w j d exit)
      (fun _ : Declines w j d exit => j+1+d.val)
      (p.initial.mass d / 2) (d.val+1) (shareRate 1 j r d) := by
  intro x M ok fit active hit
  refine wire_account p j t δ r M (nearChange w j d exit) x
    (fun _ : Declines w j d exit => j+1+d.val) e K T D (d.val+1) b R
    fund.early fund.tariff fund.rate fund.transport ok fit active _ _ (p.initial.mass d)
    (by unfold shareRate; split <;> norm_num) (p.initial.mass0 d)
    (exit_budget 1 j r d exit _) en branch (by omega) (fund.mass d) ?_ ?_
  · intro _
    change j+1 ≤ j+1+d.val ∧ j+1+d.val ≤ j + (if b then 2 else 6)
    cases b
    · simp only [Bool.false_eq_true,if_false]
      omega
    have small := triple_age en (fun xs hx => (branch xs hx).mpr rfl) d hit
    simp only [if_true]
    omega
  intro s hs
  obtain ⟨mem,ne,_⟩ := mem_filter.mp (mem_filter.mp hs).1
  exact fund.menu w s ne (mem_range.mp mem)

#print axioms funded_zero
#print axioms funded_exit
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
