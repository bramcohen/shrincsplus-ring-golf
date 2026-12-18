import Uniform2754PairedLowWidth
import Uniform2754FinalPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {u q k s blast burst cut : ℕ} {B : Pricing} {d : Fin 4} {C : RowCost (Fin q)}

theorem trimmed (b : ℕ) (F : Local (Fin q)) (i j : Bool) (g : Fin q → Status)
    (nn : ∀ i j g, 0 ≤ F i j g) :
    PrefixStep u k b F i j g ≤ avg (fun x => linear u b x defer F i j g) := by
  apply avgMono
  intro x
  unfold keepFee linear advanceFee
  refine sum_le_sum fun d _ => div_le_div_of_nonneg_right ?_ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · exact le_rfl
  exact mul_nonneg (nonnegAvg _) (nn _ _ _)

theorem keptPos (a : ℕ) (i j : Bool) (g : Fin q → Status) :
    0 ≤ keptRoll u k d C a i j g := by
  induction a generalizing i j g with
  | zero =>
    rw [keptRoll]
    exact div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (Nat.cast_nonneg _)
  | succ a ih =>
    rw [keptRoll]
    refine div_nonneg (sum_nonneg fun x _ => ?_) (Nat.cast_nonneg _)
    unfold keepFee
    refine sum_nonneg fun _ _ => div_nonneg ?_ (by positivity)
    unfold jointSum
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    apply mul_nonneg (prod_nonneg fun _ _ => costPos ..)
    unfold kept
    split
    · exact mul_nonneg (nonnegAvg _) (ih _ _ _)
    exact le_rfl

structure Seven (u q k s blast burst cut : ℕ) (d : Fin 4) (C : RowCost (Fin q)) (B : Pricing) : Prop where
  exit : ∀ wide i j g w, Fits 7 g w → Paired.active blast 7 wide w →
    (avg fun f => exitKept u k d C f i g) ≤ bill s (B 7 wide) i j w
  step : ∀ b, b<7 → ∀ wide i j w, validState w q → Paired.active blast b wide w →
    row q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b)
      (dynamic u b q s blast burst cut wide (B (b+1)) i j w) ≤ bill s (B b wide) i j w

theorem Seven.bound (h : Seven u q k s blast burst cut d C B) (hs : 0<s) (hu : Width u)
    (n : ℕ) (l : n≤7) (i j : Bool) (g : Fin q → Status) (w : Window)
    (t : Fits (7-n) g w) (wide : Bool) (a : Paired.active blast (7-n) wide w) :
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
      let D := nextBill blast burst wide (B (b+1)) (load p false + load p true)
      have m := maxLoad t v
      have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin,populationSize];omega
      apply le_trans (b:=avg (fun x => oriented g u b x (bill s D) w i j p))
      · apply avgMono
        intro x
        apply compressExact t x i j p v
        intro i' j' g' k z W H
        have r' : Paired.active blast (b+1) (route blast burst wide (load p false+load p true) W.k)
            (promote W) := by
          refine ⟨recent_next a.1,promote_twice W,?_⟩
          by_cases y : blast ≤ W.k
          · left;simp [route,y]
          exact Or.inr (Or.inr (Nat.lt_of_not_ge y))
        have hp := H.promoteFits
        change Fits (b+1) _ _ at hp
        unfold bill D nextBill
        rw [show b+1=7-n by unfold b;omega] at hp r' ⊢
        exact ih (by omega) i' j' g' _ hp _ r'
      rw [sharedEq v t r,Fintype.card_fin,dynamic,scheduleAt,if_pos m]
      have z : lanes (load p false) (load p true)=load p := by funext x;cases x <;> rfl
      rw [z]
      exact invoiceUpper _ _ _ _ _ _ _ _ _ _
    intro e l
    unfold dynamic scheduleAt
    split
    · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact le_rfl
theorem Seven.scalar (hu : Width u) (hs : 0<s) (h : Seven u q k s blast burst cut d C B) (seen : Bool) :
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
  have a : Paired.active blast 0 false (origin K.card) := by
    exact ⟨⟨fun _ => rfl,fun _ => rfl, fun _ => rfl⟩,rfl,Or.inr (Or.inl rfl)⟩
  exact mul_le_mul_of_nonneg_left (h.bound hs hu 7 le_rfl _ _ _ _ (rootFits K) false a) (by positivity)


#print axioms Seven.scalar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
