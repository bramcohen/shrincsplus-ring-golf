import Uniform2754ChainLateProofProfileBound
import Uniform2754ChainLateProofReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {I : Type} (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
  (label : Ticket → I → Profile) (S : Finset Profile) (mass : Profile → ℚ)

def part (x : Ticket) (p : Profile) :=
  ∑ a ∈ (s x).filter (fun a => label x a = p), probability (history (v x a).H)

def total (k : Fin 3) (n j d : ℕ) :=
  ∑ p ∈ S, mass p * (2 * p.quote k n j d)

theorem fromParts
    (all : ∀ x, ∀ a ∈ s x, label x a ∈ S)
    (rates : ∀ x, ∀ a ∈ s x, (label x a).covers (v x a))
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x => part s v label x p) ≤ mass p)
    (d : ℕ) :
    Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ total S mass k n j d := by
  have step (x : Ticket) : (∑ a ∈ s x, (v x a).price d) ≤
      ∑ p ∈ S, (2 * p.quote k n j d) * part s v label x p := by
    rw [← sum_fiberwise_of_maps_to (all x) (fun a => (v x a).price d)]
    refine sum_le_sum fun p _ => ?_
    rw [part,mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨mem,eq⟩ := mem_filter.mp ha
    have bound := Profile.bound (rates x a mem) d
    rw [eq] at bound
    exact bound.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (avgMono step) (Load.capPos k)).trans ?_
  rw [meanSum,mul_sum,total]
  apply sum_le_sum
  intro p hp
  rw [avgTimes,mul_left_comm,mul_comm (2 * p.quote k n j d)]
  exact mul_le_mul_of_nonneg_right (paid p hp) (mul_nonneg (by norm_num) (p.quoteNN ..))

theorem byProfile {h : ℕ} (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (all : ∀ x, ∀ a ∈ s x, label x a ∈ S)
    (rates : ∀ x, ∀ a ∈ s x, (label x a).covers (v x a))
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x => part s v label x p) ≤ mass p)
    (nn : ∀ p ∈ S, 0 ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c (total S mass k n j) :=
  price hn hj lo hh last c s v cover _ (fun d _ => fromParts s v label S mass all rates paid d)
    (fun d _ => sum_nonneg fun p hp =>
      mul_nonneg (nn p hp) (mul_nonneg (by norm_num) (p.quoteNN ..)))
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {I : Type} (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
  (fund : ∀ x a, Reserve (v x a))
  (label : Ticket → I → Profile) (S : Finset Profile) (mass : Profile → ℚ)

def fundedPart (x : Ticket) (p : Profile) :=
  ∑ a ∈ (s x).filter (fun a => label x a = p), probability (history (v x a).H) * (fund x a).cost

theorem fromFunded
    (all : ∀ x, ∀ a ∈ s x, label x a ∈ S)
    (rates : ∀ x, ∀ a ∈ s x, (fund x a).fits (label x a))
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x => fundedPart s v fund label x p) ≤ mass p)
    (d : ℕ) :
    Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ total S mass k n j d := by
  have step (x : Ticket) : (∑ a ∈ s x, (v x a).price d) ≤
      ∑ p ∈ S, (2 * p.quote k n j d) * fundedPart s v fund label x p := by
    rw [← sum_fiberwise_of_maps_to (all x) (fun a => (v x a).price d)]
    refine sum_le_sum fun p _ => ?_
    rw [fundedPart,mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨mem,eq⟩ := mem_filter.mp ha
    have bound := Reserve.price (fund x a) (rates x a mem) d
    rw [eq] at bound
    exact bound.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (avgMono step) (Load.capPos k)).trans ?_
  rw [meanSum,mul_sum,total]
  apply sum_le_sum
  intro p hp
  rw [avgTimes,mul_left_comm,mul_comm (2 * p.quote k n j d)]
  exact mul_le_mul_of_nonneg_right (paid p hp) (mul_nonneg (by norm_num) (p.quoteNN ..))

theorem byFundedProfile {h : ℕ} (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (all : ∀ x, ∀ a ∈ s x, label x a ∈ S)
    (rates : ∀ x, ∀ a ∈ s x, (fund x a).fits (label x a))
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x => fundedPart s v fund label x p) ≤ mass p)
    (nn : ∀ p ∈ S, 0 ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c (total S mass k n j) :=
  price hn hj lo hh last c s v cover _ (fun d _ => fromFunded s v fund label S mass all rates paid d)
    (fun d _ => sum_nonneg fun p hp =>
      mul_nonneg (nn p hp) (mul_nonneg (by norm_num) (p.quoteNN ..)))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
