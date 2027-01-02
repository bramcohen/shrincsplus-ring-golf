import Uniform2752RetainedTicketCap
import Uniform2752LargeFirstAllowance
import Uniform2752LargeFirstTrialBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts FirstCover.UnionLaw FirstCover.Refresh
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {q : ℕ} (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ)
    (k : Fin 3) (e j : ℕ) (b : Bool)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def chronological : Prop :=
  ∀ t, FirstCover.admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∀ r : Ticket,
    let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
    let T := termList K q z u d
    p.allowance k q j t n.val r .normal p.initial.zero
      (Tariff.zeroWeights P k j t S K T δ D r) (fun _ _ => none) ∧
    ∀ (a : Fin 6) (exit : Bool), let c := Physical.exitChange k j r a exit
      p.allowance k q j t n.val r c (p.initial.mass a / 2)
        (Tariff.nearWeights P k j t S K T δ D r a exit) (fun l => BoundaryFrame.assign l c)

theorem physical_of_chronological (hj : j < 36)
    (bound : chronological p P K z u d k e j b) :
    (spec p P K z u d).physicalCap k e j b := by
  apply physical_of_assigned
  intro t ht S hs n δ r
  let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
  let T := termList K q z u d
  have en : ∀ xs ∈ D, Contacts.Sieve.Large.Enumerated xs :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨h0,h1⟩ := bound t ht S hs n δ r
  let Z := p.zero_census P k j t S K T δ D r h0
  let E := fun a exit => p.near_census P k j t S K T δ D r hj a exit (h1 a exit)
  refine ⟨Z.records,fun a exit => (E a exit).records,?_,?_⟩
  · intro v M
    rw [Z.grouped]
    simp [Tariff.zeroWeights,T,D]
  · intro a v M
    refine (Tariff.exit_total P k j t S K T δ D a r v M en).symm.trans ?_
    refine sum_congr rfl fun exit _ => ?_
    exact ((E a exit).grouped v M).symm

def pricedHistories : Prop :=
  ∀ t, FirstCover.admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∀ r : Ticket,
    let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
    let T := termList K q z u d
    p.historyPrices P k j t S K T δ D r .normal p.initial.zero
      (fun (_ : Unit) _ => none) (fun _ _ => True) (fun _ _ _ _ => True) 0 1 ∧
    ∀ (a : Fin 6) (exit : Bool), let c := Physical.exitChange k j r a exit
      p.historyPrices P k j t S K T δ D r c (p.initial.mass a / 2)
        (fun l => BoundaryFrame.assign l c) (Tariff.exitTest k j r a exit)
        (Tariff.nearTest a) (a.val+1) (Tariff.shareRate k j r a)

theorem physical_of_priced (hj : j < 36)
    (bound : pricedHistories p P K z u d k e j b) :
    (spec p P K z u d).physicalCap k e j b := by
  apply physical_of_chronological p P K z u d k e j b hj
  intro t ht S hs n δ r
  let D := FirstCover.routes.filter fun xs => FirstCover.triple xs = b
  let T := termList K q z u d
  have en : ∀ xs ∈ D, Contacts.Sieve.Large.Enumerated xs :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨normal,exits⟩ := bound t ht S hs n δ r
  constructor
  · apply p.normal_allowance P k j t S K T δ D r
    apply p.budget_of_priced
    · exact hs
    · exact zero_le_one
    exact normal
  intro a exit c
  apply p.exit_allowance P k j t S K T δ D r en a exit c
  apply p.budget_of_priced
  · exact hs
  · unfold Tariff.shareRate
    split <;> norm_num
  exact exits a exit

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
