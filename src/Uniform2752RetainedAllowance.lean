import Uniform2752RetainedTicketCap
import Uniform2752LargeFirstAllowance

/-! RetainedContact2752 §§1–3. Reduce the physical obligation to the
two chronological bounds with the actual marker names and exits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts FirstCover.UnionLaw FirstCover.Refresh
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
variable {q : ℕ} (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ)
    (k : Fin 3) (e j : ℕ) (b : Bool)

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

#print axioms physical_of_chronological
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
