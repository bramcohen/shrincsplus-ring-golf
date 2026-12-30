import Uniform2752LargeFirstTrialRecords

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]

variable (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

def trialBill (d : ℕ) (β : ℚ) : ℚ :=
  ∑ xs ∈ D with nearTag xs = d,
    let U := routeDates (Event.path k r) j M xs
    β * ((∑ m ∈ plans (Event.path k r) U j T,
      ∑ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        pickCost U K T m * listFee (gaps xs.toFinset) (P.need xs) a *
          ((jointRecords P k j t S δ r M names live keep xs m a).card : ℚ)) /
        Fintype.card (Draws k q))

theorem trial_total (d : ℕ) (β : ℚ) :
    (∑ v, ∑ l, ∑ _ ∈ names v l,
      trialWeight P k j t S K T δ D r v M d (keep l) *
        (if live v l then β else 0)) =
      trialBill P k j t S K T δ D r M names live keep d β := by
  refine Eq.trans (Retained.Prefix.gather names
    (fun v g => positioned (relSites k (r,v)) 0 g δ) live
    (D.filter fun xs => nearTag xs = d)
    (fun v xs => footprintFee k j xs t r M S K T v)
    (fun v l xs => markerTrials (BoundaryFrame.frame (Event.path k r) j) (bundle45 k v)
      (j+1) xs (P.len xs) (P.need xs) (keep l xs)) β) ?_
  exact sum_congr rfl fun xs _ => congrArg (fun c => β * (c / Fintype.card (Draws k q)))
    (joint_count P k j t S K T δ r M names live keep xs)

theorem zero_total (orders : Draws k q → Unit → Finset Y) :
    (∑ v, ∑ l, ∑ _ ∈ orders v l, tagWeight P k j t S K T δ D 0 r v M) =
    trialBill P k j t S K T δ D r M orders (fun _ _ => True)
      (fun _ _ _ _ => True) 0 1 := by
  rw [← trial_total]
  simp only [zero_trials,if_true,mul_one]

def shareRate (a : Fin 6) : ℚ :=
  if BoundaryFrame.initialZeros (Event.path k r) j (a.val+1) then 1 else 1/2

def exitTest (a : Fin 6) (e : Bool) (v : Draws k q) (l : Fin q) : Prop :=
  BoundaryFrame.initialZeros (Event.path k r) j (a.val+1) →
    BoundaryFrame.enters (bundle45 k v) (Event.path k r) l (j+1+a.val) = e

theorem near_total (orders : Draws k q → Fin q → Finset Y)
    (a : Fin 6) (e : Bool) (en : ∀ xs ∈ D, Enumerated xs) :
    (∑ v, ∑ l, ∑ _ ∈ orders v l, exitWeight P k j t S K T δ D a r v M e l) =
    trialBill P k j t S K T δ D r M orders (exitTest k j r a e)
      (nearTest a) (a.val+1) (shareRate k j r a) := by
  rw [← trial_total]
  refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => sum_congr rfl fun y _ => ?_
  rw [near_trials _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ en]
  unfold BoundaryFrame.exitShare exitTest shareRate
  split_ifs <;> first | rfl | (exfalso; tauto)

#print axioms zero_total
#print axioms near_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
