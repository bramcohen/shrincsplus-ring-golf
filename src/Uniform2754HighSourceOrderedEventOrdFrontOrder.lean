import Uniform2754HighSourceOrderedEventOrdFrontPrices
import Uniform2754HighSourceOrderedEventOrdIncreasingPreserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def Better (p : Fin 4) (m n : Res) : Prop :=
  ∀ i, if i = p then (n i = true → m i = true) else (m i = true → n i = true)

structure FrontPay (p : Fin 4) (F : Res → Bool → ℚ) : Prop where
  nn : ∀ m c, 0 ≤ F m c
  mask : ∀ m n, Better p m n → ∀ c, F m c ≤ F n c
  companion : ∀ m, F m false ≤ F m true

theorem better_update {p : Fin 4} {m n : Res} (h : Better p m n) (d : Fin 4) (b : Bool) :
    Better p (Function.update m d b) (Function.update n d b) := by
  intro i
  by_cases e : i = d
  · subst i
    simp
  simpa [Function.update_apply,e] using h i

theorem better_hit (p d : Fin 4) (m : Res) (hd : d ≠ p) :
    Better p (Function.update m d false) (Function.update m d true) := by
  intro i
  by_cases e : i = d
  · subst i
    simp [hd]
  simp [e]

theorem better_front (p : Fin 4) (m : Res) :
    Better p (Function.update m p true) (Function.update m p false) := by
  intro i
  by_cases e : i = p
  · subst i
    simp
  simp [e]

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Fin 4) (endPay : Res → Bool → ℚ)

theorem front_mono (he : FrontPay p endPay) (n : ℕ) :
    ∀ m m', Better p m m' → ∀ c,
      frontBack k a pat p endPay n m c ≤ frontBack k a pat p endPay n m' c := by
  induction n with
  | zero => exact he.mask
  | succ n ih =>
    intro m m' h c
    let d : Fin 4 := ⟨3-n,by omega⟩
    let F := frontBack k a pat p endPay n
    have hs : ∀ b c, F (Function.update m d b) c ≤ F (Function.update m' d b) c :=
      fun b c => ih _ _ (better_update h d b) c
    cases c
    · let W := fun (u : Res) => if d = p then F (Function.update u d false) false
        else F (Function.update u d true) false
      have hu : W m ≤ W m' := by
        unfold W
        split
        · exact hs false false
        exact hs true false
      exact away_mono k (a+d.val) (hs false false) hu (hs false true)
    exact div_le_div_of_nonneg_right (add_le_add (hs true false) (hs (pat d) true))
      (by norm_num)

#print axioms front_mono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
