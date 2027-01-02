import Uniform2752LargeFirstCensus
import Uniform2752LargeFirstNamedTag
import Uniform2752RetainedTicket

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Donor Ordering UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {q h : ℕ}

theorem tape_support (p : Tariff) (k : Fin 3) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (z : Fin 11) :
    let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
    ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support := by
  let b : Pool (Option (Fin q)) Ranks := fun _ z => ⟨0,(Paths.limits z.val).1⟩
  intro C l hl
  unfold C at hl ⊢
  rw [← recover_fresh k r v b z] at hl
  rw [← recover_turn k r v b z]
  exact supported k (tapeBucket k r v b) (rerank k r (b none)) z l hl

def allowance {L : Type} [Fintype L] (p : Tariff) (k : Fin 3) (q j : ℕ)
    (t : Timeline) (n : ℕ) (r : Ticket) (c : Change) (front : ℚ)
    (w : Weights k q L) (labels : L → Fin 11 → Option (Fin q)) : Prop :=
  ∀ x, let N := p.historyMask k t (Event.path k r) c x
    p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
    (∑ v, ∑ l, w v N l * (p.copies k t r v c (labels l) x : ℚ)) ≤
      (Fintype.card (Moves t c) : ℚ) * front *
        ((∏ z, p.directionFee k j t c z (N z)) * p.shiftFactor k q t n)

variable (p : Tariff) (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket)

def zeroWeights : Weights k q Unit :=
  fun v M _ => tagWeight P k j t S K T δ D 0 r v M

def nearWeights (a : Fin 6) (e : Bool) : Weights k q (Fin q) :=
  fun v M l => exitWeight P k j t S K T δ D a r v M e l

theorem zero_census (bound : p.allowance k q j t h r .normal p.initial.zero
    (zeroWeights P k j t S K T δ D r) (fun _ _ => none)) :
    p.Census k q j t h r .normal p.initial.zero
      (zeroWeights P k j t S K T δ D r) (fun _ _ => none) := by
  refine ⟨fun v M _ => zero_nonneg P k j t S K T δ D r v M,
    fun v M _ => zero_counts P k j t S K T δ D r v M,?_,bound⟩
  intro v M l _ z
  exact ⟨fun _ h => by contradiction,rfl,p.tape_support k r v z⟩

theorem near_census (hj : j < 36) (a : Fin 6) (e : Bool)
    (bound : let c := Retained.Physical.exitChange k j r a e
      p.allowance k q j t h r c (p.initial.mass a / 2)
        (nearWeights P k j t S K T δ D r a e) (fun l => BoundaryFrame.assign l c)) :
    let c := Retained.Physical.exitChange k j r a e
    p.Census k q j t h r c (p.initial.mass a / 2)
      (nearWeights P k j t S K T δ D r a e) (fun l => BoundaryFrame.assign l c) := by
  intro c
  refine ⟨fun v M l => exit_nonneg P k j t S K T δ D a r v M e l,
    fun v M l h => (exit_live P k j t S K T δ D a r v M e l h).1,?_,bound⟩
  intro v M l live z
  obtain ⟨_,mark,share⟩ := exit_live P k j t S K T δ D a r v M e l live
  obtain ⟨mem,eq⟩ := BoundaryFrame.assign_fits hj a e mark share z
  exact ⟨mem,eq,p.tape_support k r v z⟩

#print axioms tape_support
#print axioms zero_census
#print axioms near_census
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
