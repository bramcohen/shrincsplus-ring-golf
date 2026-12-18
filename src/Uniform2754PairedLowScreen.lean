import Uniform2754PairedLowWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
open Contacts Paths Finset RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

structure ScreenRoll (u q s blast burst cut : ℕ) (B : Pricing) : Prop where
  guard : ∀ wide i j w, validState w q → active blast 11 wide w →
    totalInt w q i j * (s:ℤ) ≤ (B 11 wide i j w:ℤ)*totalDen q
  step : ∀ b, b<11 → ∀ wide i j w, validState w q → active blast b wide w →
    ∃ actual : Bool,
    row q (branchBase actual w (bandWidth u b) b q) (branchCode actual w (bandWidth u b) b q) (branchDen actual (bandWidth u b) b)
      (dynamic (bandWidth u b) b q s blast burst cut actual (B (b+1)) i j w) ≤ bill s (B b wide) i j w

variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem ScreenRoll.bound (h : ScreenRoll u q s blast burst cut B) (hs : 0<s) (hu : Width u)
    (n : ℕ) (l : n≤11) (i j : Bool) (g : Fin q → Status) (w : Window)
    (t : Fits (11-n) g w) (wide : Bool) (a : active blast (11-n) wide w) :
    expected u defer finalFee n i j g ≤ bill s (B (11-n) wide) i j w := by
  induction n generalizing i j g w wide with
  | zero =>
    rw [expectedZero]
    have z := terminalBound t i j
    rw [Fintype.card_fin] at z
    exact z.trans (terminalQuote _ _ (validFits t) i j s _ hs (h.guard wide i j w (validFits t) a))
  | succ n ih =>
    let b := 11-(n+1)
    have hb : b<11 := by unfold b;omega
    let wid := bandWidth u b
    obtain ⟨actual,r⟩ := h.step b hb wide i j w (validFits t) a
    have c := branchCapacity t (bandOK hu b) hb actual
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans (b:=avg (fun x => linear wid b x defer (expected u defer finalFee n) i j g))
    · apply avgMono;intro x;exact widen hu hb x n i j g
    apply le_trans _ r
    refine stepBound q _ _ _ _ g wid b (expected u defer finalFee n) i j c ?_ ?_
    · intro p v
      let D := nextBill blast burst actual (B (b+1)) (load p false + load p true)
      have m := maxLoad t v
      have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin,populationSize];omega
      apply le_trans (b:=avg (fun x => oriented g (bandWidth u b) b x (bill s D) w i j p))
      · apply avgMono
        intro x
        apply compressExact t x i j p v
        intro i' j' g' k z W H
        have r' : active blast (b+1) (route blast burst actual (load p false+load p true) W.k)
            (promote W) := by
          refine ⟨recent_next a.1,promote_twice W,?_⟩
          by_cases y : blast ≤ W.k
          · left;simp [route,y]
          exact Or.inr (Or.inr (Nat.lt_of_not_ge y))
        have hp := H.promoteFits
        change Fits (b+1) _ _ at hp
        unfold bill D nextBill
        rw [show b+1=11-n by unfold b;omega] at hp r' ⊢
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
theorem ScreenRoll.scalar (hu : Width u) (hs : 0<s) (h : ScreenRoll u q s blast burst cut B) (seen : Bool) :
    normalized u seen (exactFee u (H:=Fin q)) ≤ starting u q seen (bill s (B 0 false)) := by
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
  have a : active blast 0 false (origin K.card) := by
    exact ⟨⟨fun _ => rfl,fun _ => rfl, fun _ => rfl⟩,rfl,Or.inr (Or.inl rfl)⟩
  exact mul_le_mul_of_nonneg_left (h.bound hs hu 11 le_rfl _ _ _ _ (rootFits K) false a) (by positivity)

variable {a : ℕ}
theorem byScreenRoll (k : Fin 3) (h : ScreenRoll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q false (B 0 false) ≤ a * (Event.width k)^q) :
    Upper k q a := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) false).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q false (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q false (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p

#print axioms byScreenRoll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
