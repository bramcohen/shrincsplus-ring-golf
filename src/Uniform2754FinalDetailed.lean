import Uniform2754FinalRetained
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {u q k s blast burst cut : ℕ} {B : Pricing} {d : Fin 4} {C : RowCost (Fin q)}


def eligible (blast b : ℕ) (wide : Bool) (w : Window) :=
  recent b w ∧ (wide=true ∨ b=0 ∨ w.k<blast)

def exactNext (blast burst : ℕ) (wide : Bool) (D : Bool → Bill) (d : ℕ) : Bill :=
  fun i j w => D (route blast burst wide d w.k) i j w

def exactSchedule (u b q s blast burst cut : ℕ) (wide : Bool) (D : Bool → Bill)
    (i j : Bool) (w : Window) (e l : ℕ) :=
  scheduleAt u b q s w i j (exactNext blast burst wide D (e+l)) cut e l

structure Detailed (u q k s blast burst cut : ℕ) (d : Fin 4) (C : RowCost (Fin q)) (B : Pricing) : Prop where
  exit : ∀ wide i j g w, Fits 7 g w → eligible blast 7 wide w →
    (avg fun f => exitKept u k d C f i g) ≤ bill s (B 7 wide) i j w
  step : ∀ b, b<7 → ∀ wide i j w, validState w q → eligible blast b wide w →
    row q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b)
      (exactSchedule u b q s blast burst cut wide (B (b+1)) i j w) ≤ bill s (B b wide) i j w

theorem Detailed.bound (h : Detailed u q k s blast burst cut d C B) (hs : 0<s) (hu : Width u)
    (n : ℕ) (l : n≤7) (i j : Bool) (g : Fin q → Status) (w : Window)
    (t : Fits (7-n) g w) (wide : Bool) (a : eligible blast (7-n) wide w) :
    keptRoll u k d C n i j g ≤ bill s (B (7-n) wide) i j w := by
  induction n generalizing i j g w wide with
  | zero =>
    exact h.exit wide i j g w t a
  | succ n ih =>
    let b := 7-(n+1)
    have hb : b<7 := by unfold b;omega
    have c := branchCapacity t hu (show b<11 by omega) wide
    rw [keptRoll]
    apply le_trans (trimmed (u:=u) (k:=k) b (keptRoll u k d C n) i j g (keptPos n))
    apply le_trans _ (h.step b hb wide i j w (validFits t) a)
    refine stepBound q _ _ _ _ g u b (keptRoll u k d C n) i j c ?_ ?_
    · intro p v
      let D := exactNext blast burst wide (B (b+1)) (load p false + load p true)
      have m := maxLoad t v
      have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin,populationSize];omega
      apply le_trans (b:=avg (fun x => oriented g u b x (bill s D) w i j p))
      · apply avgMono
        intro x
        apply compressExact t x i j p v
        intro i' j' g' k z W H
        have r' : eligible blast (b+1) (route blast burst wide (load p false+load p true) W.k)
            W := by
          refine ⟨recent_next (t:=0) a.1,?_⟩
          by_cases y : blast ≤ W.k
          · left;simp [route,y]
          exact Or.inr (Or.inr (Nat.lt_of_not_ge y))
        have hp := H
        change Fits (b+1) _ _ at hp
        unfold bill D exactNext
        rw [show b+1=7-n by unfold b;omega] at hp r' ⊢
        exact ih (by omega) i' j' g' _ hp _ r'
      rw [sharedEq v t r,Fintype.card_fin,exactSchedule,scheduleAt,if_pos m]
      have z : lanes (load p false) (load p true)=load p := by funext x;cases x <;> rfl
      rw [z]
      exact invoiceUpper _ _ _ _ _ _ _ _ _ _
    intro e l
    unfold exactSchedule scheduleAt
    split
    · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact le_rfl
theorem Detailed.scalar (hu : Width u) (hs : 0<s) (h : Detailed u q k s blast burst cut d C B) (seen : Bool) :
    normalized u seen (H:=Fin q) (fun _ => keptRoll u k d C 7) ≤ starting u q seen (bill s (B 0 false)) := by
  let F := bill s (B 0 false)
  let f (k : ℕ) := ((u-1:ℕ):ℚ)^(q-k) * F false seen (origin k)
  have z : starting u q seen F = (∑ K : Finset (Fin q), f K.card) / (u:ℚ)^q := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  rw [normalized,z,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [Fintype.card_fin,f]
  have a : eligible blast 0 false (origin K.card) := by
    exact ⟨⟨fun _ => rfl,fun _ => rfl, fun _ => rfl⟩,Or.inr (Or.inl rfl)⟩
  exact mul_le_mul_of_nonneg_left (h.bound hs hu 7 le_rfl _ _ _ _ (rootFits K) false a) (by positivity)


theorem Detailed.integer (t : Fin 3) {a : ℕ}
    (h : Detailed (Event.width t) q k (2^192) blast burst cut d C B)
    (p : firstSum (Event.width t) q false (B 0 false) ≤ a * (Event.width t)^q) :
    rawKept (Event.width t) k d C ≤ a/(2:ℚ)^192 := by
  refine (h.scalar (widthOK t) (by positivity) false).trans ?_
  have y : 0 < Event.width t := by
    have z := widthOK t
    rcases z with z|z|z <;> omega
  have e : starting (Event.width t) q false (bill (2^192) (B 0 false)) =
      (firstSum (Event.width t) q false (B 0 false):ℚ) / (Event.width t:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p


end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def precisePrice (a : Amounts) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    Load.unitCap k * (a k i ⟨j.val-28,by unfold covers at h;omega⟩ / (2:ℚ)^192)
    else 0

def DetailedChecks (guide : Guide) (a : Amounts) :=
  ∀ (k : Fin 3) (i : Fin 28), 2 < i.val+1 → ∀ d : Fin 4,
    ∃ blast burst cut B, Detailed (Event.width k) (i.val+1) 26 (2^192) blast burst cut d
        (timedComputed guide k (i.val+1) d) B ∧
      Paired.firstSum (Event.width k) (i.val+1) false (B 0 false) ≤
        a k i d * (Event.width k)^(i.val+1)

theorem DetailedChecks.charge {guide : Guide} {a : Amounts} (h : DetailedChecks guide a) :
    tableCost (keptLayers (timedComputed guide) 26) ≤ tableCost (precisePrice a) := by
  apply tableMono
  intro k i
  unfold keptLayers precisePrice
  dsimp only
  split
  · exact le_rfl
  next high =>
    apply sum_le_sum
    intro j _
    split
    · obtain ⟨_,_,_,_,cert,price⟩ := h k i (by omega) ⟨j.val-28,by unfold covers at *;omega⟩
      exact mul_le_mul_of_nonneg_left (Detailed.integer k cert price) (Load.capPos _)
    exact le_rfl
#print axioms DetailedChecks.charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
