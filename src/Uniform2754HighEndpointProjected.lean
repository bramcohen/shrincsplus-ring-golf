import Uniform2754ChainLateProofUnconditional
import Uniform2754ChainLateProofCensus
import Uniform2754ChainLateProofReserveMass
/-! Load-general projected first-marker bound (danieljperry-c1, D1 endpoints).

`LateCount.moment`, `Full.invoice` and `Full.price` carry `hn : n ≤ 28`, which they use only to
feed `shapeBound`'s `m ≤ 30`.  Endpoint loads run to 78, so the same statements are repeated here
with the template count supplied as a parameter `SC` together with the covering hypothesis
`count`.  Nothing else changes: `momentOn`, `invoiceOn` and `priceOn` have the same proofs as
`moment`, `invoice` and `price`, and instantiating `SC := shapeCount` with `count` from
`shapeBound` recovers them verbatim for `n ≤ 28`.

Primary's `Uniform2753WideMoments` solves the same problem for the census route with
`wideCount h m = if m ≤ 30 then shapeCount h m else (templates h m).card`, and its `censusAll`
is `censusBoundOn` with that choice of count; prefer it where its imports are available.  It
imports `Uniform2754ChainRepairPhysicalBill`, whose closure contains the table modules that need
more than 15 GiB, so the statements here are the ones that check on a smaller host, and they
leave the count free for routes that are not the census.

`priceOn` is the interface the endpoint certificates need: given a prefix cover by `Population`s
and an upper bound `M` on the prefix mass, it prices one complete class at one date and load.
Certifying that mass is the open item; this file fixes everything around it. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

/-- `projectedBill` with the template count supplied rather than fixed to `shapeCount`. -/
def wideBillOn (SC : ℕ → ℕ → ℕ) (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) :=
  (∑ m ∈ sizes n h c, (SC h m:ℚ) * M (degree h m)) * leafFactor n (j+1)

theorem wideBill_eq (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) :
    wideBillOn shapeCount n j h c M = projectedBill n j h c M := rfl

theorem momentOn (SC : ℕ → ℕ → ℕ) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (F : Ticket → ℕ → ℚ) (M : ℕ → ℚ)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤
      (templates h m).card * F x (degree h m))
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => F x d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ wideBillOn SC n j h c M := by
  refine (afterLeaf hj hh c seen needed _ pay).trans ?_
  rw [wideBillOn,←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m hm
  obtain ⟨_,_,v⟩ := mem_filter.mp hm
  rw [avgTimes,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (upper _ v) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count m hm)) (nn _ v))

namespace Full
open Return.OrbitBill
variable {I : Type}

theorem invoiceOn (SC : ℕ → ℕ → ℕ) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m)
    (P : Ticket → Bucket n → Prop)
    (seen : ∀ b, Exposed k (j+1) (fun x => P x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → P x b)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, P x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ wideBillOn SC n j h c M :=
  momentOn SC hj lo hh c count seen needed (fun x d => ∑ a ∈ s x, (v x a).price d) M
    (fun x m _ => earlier (s x) (v x) m (P x) hh last (cover x)) upper nn

/-- `price` without `n ≤ 28`: one complete class at one date and load, from a prefix cover and
    an upper bound on the prefix mass. -/
theorem priceOn (SC : ℕ → ℕ → ℕ) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ wideBillOn SC n j h c M :=
  invoiceOn SC hj lo hh last c count (prior k j) observed (fun _ _ e => e.1.1.2) s v cover M
    upper nn

/-- `Forest.Physical.span`, repeated here so that this file stays clear of the gap ledger;
    the two are definitionally equal. -/
def spanAt (j : ℕ) := min 11 (45-j)

/-- The endpoint instance: every date `j = 26..43` satisfies the three side conditions of
    `priceOn` at `h = span j`. -/
theorem spanFits {j : ℕ} (lo : 26 ≤ j) (hi : j < 44) :
    2 ≤ spanAt j ∧ spanAt j ≤ 11 ∧ j + spanAt j ≤ 46 := by
  unfold spanAt
  omega


/-! ### The census route at any load

`byFundedProfile`, `measured` and `censusBound` are repeated with the template count as a
parameter, so that the census route also applies at the endpoint loads 29..78. -/

section Funded
variable {I : Type} (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
  (fund : ∀ x a, Reserve (v x a))
  (label : Ticket → I → Profile) (S : Finset Profile) (mass : Profile → ℚ)

theorem byFundedProfileOn (SC : ℕ → ℕ → ℕ) {h : ℕ} (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (all : ∀ x, ∀ a ∈ s x, label x a ∈ S)
    (rates : ∀ x, ∀ a ∈ s x, (fund x a).fits (label x a))
    (paid : ∀ p ∈ S, Load.unitCap k * avg (fun x => fundedPart s v fund label x p) ≤ mass p)
    (nn : ∀ p ∈ S, 0 ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤ wideBillOn SC n j h c (total S mass k n j) :=
  priceOn SC hj lo hh last c count s v cover _
    (fun d _ => fromFunded s v fund label S mass all rates paid d)
    (fun d _ => sum_nonneg fun p hp =>
      mul_nonneg (nn p hp) (mul_nonneg (by norm_num) (p.quoteNN ..)))

end Funded

variable (hn : 0 < n) (hj : j < 44)

theorem measuredOn (SC : ℕ → ℕ → ℕ) {h : ℕ} (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m)
    (mass : Profile → ℚ)
    (upper : ∀ p ∈ grid n, census k hn hj p ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤
      wideBillOn SC n j h c (total (grid n) mass k n j) := by
  refine byFundedProfileOn (regions k hn hj) (representative k hn hj)
    (fun x H => leave _ (exactSnapshot (representative k hn hj x H)).keep)
    (regionLabel k hn hj) (grid n) mass SC (by omega) lo hh last c count
    (regionCover k hn hj) (fun x H _ => inGrid _) (fun x H _ => (exactSnapshot _).rates) ?_
    (fun p hp => (censusNN k hn hj p).trans (upper p hp))
  intro p hp
  refine le_trans ?_ (upper p hp)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro H hH
  have eq := (represents k hn hj x (mem_filter.mp hH).1).1
  rw [eq]
  exact le_rfl

/-- `censusBound` at any load: the actual census prices one complete class at one date, with the
    template count supplied. -/
theorem censusBoundOn (SC : ℕ → ℕ → ℕ) {h : ℕ} (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (count : ∀ m ∈ sizes n h c, (templates h m).card ≤ SC h m) :
    occurrenceCost (completeClass j h hh c) k n ≤
      wideBillOn SC n j h c (total (grid n) (census k hn hj) k n j) :=
  measuredOn hn hj SC lo hh last c count _ (fun _ _ => le_rfl)

#print axioms byFundedProfileOn
#print axioms measuredOn
#print axioms censusBoundOn

#print axioms momentOn
#print axioms invoiceOn
#print axioms priceOn
#print axioms wideBill_eq
end Full
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
