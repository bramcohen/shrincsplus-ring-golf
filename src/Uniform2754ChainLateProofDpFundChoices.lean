import Uniform2754ChainLateProofDpFunds
import Uniform2754ChainLateProofDpConcrete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
section
variable {D E : Type} {R : D → E → Prop} {cost : E → ℚ} {U : Finset D} {w : ℚ}
variable {n : ℕ} (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (i mode : ℕ) (f : Output → ℚ)
    (P : ℕ → Finset (Fin n)) (used : Finset (Fin n))

def directTest (T : Bool → Bool → D → Prop) (d : D) :=
  ((T true true d ∨ T false true d) ∨ T false false d) ∨ T true false d

theorem fund_direct (T : Bool → Bool → D → Prop)
    (cc fc : ℚ) (rebate : Bool) (hit far join : ℚ)
    (ch : Funds R cost U w (T true true) (cc/2 * hit))
    (fh : Funds R cost U w (T false true) (fc/2 * hit))
    (fp : Funds R cost U w (T false false) (fc/2 * (if rebate then 1 else 2) * far))
    (cp : Funds R cost U w (T true false) (cc/2 * join)) :
    Funds R cost U w (directTest T) (directBill cc fc rebate hit far join) := by
  have eq : directBill cc fc rebate hit far join =
      cc/2 * hit + fc/2 * hit + fc/2 * (if rebate then 1 else 2) * far + cc/2 * join := by
    cases rebate <;> simp only [directBill,Bool.false_eq_true,if_false,if_true] <;> ring
  rw [eq]
  exact ((ch.add fh).add fp).add cp

def pairTest (a c : ℕ) (T : Fin n → Fin n → D → Prop) (d : D) :=
  ∃ l ∈ P a, ∃ q ∈ (P c).erase l, T l q d

theorem fund_pair (a c : ℕ) (T : Fin n → Fin n → D → Prop)
    (part : ∀ l ∈ P a, ∀ q ∈ (P c).erase l, Funds R cost U w (T l q)
      (laneRate rate a used (t+1) 1024 l * laneRate rate c used (t+1) 1023 q *
      f (out j t h (joined i mode) (a+c) true h.pending true 3))) :
    Funds R cost U w (pairTest P a c T) (pairLanes j t rate h i mode f P used a c) := by
  unfold pairLanes pairTest
  simp only [sum_mul]
  refine Funds.sum (P a) (fun l d => ∃ q ∈ (P c).erase l, T l q d) _ ?_
  intro l m
  exact Funds.sum ((P c).erase l) (T l) _ (part l m)

#print axioms fund_direct
#print axioms fund_pair
end

variable {D E : Type} {R : D → E → Prop} {cost : E → ℚ} {U : Finset D} {w : ℚ}
variable {n : ℕ} (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (i mode : ℕ) (f : Output → ℚ)
    (P : ℕ → Finset (Fin n)) (used : Finset (Fin n))

abbrev allowIdle := (h.pending && mode = 0 || h.live ≠ 0) = true

abbrev allowDirect (a : ℕ) := (a = 1 || 9 ≤ ageAt j t) = true

abbrev allowFirst (a : ℕ) := (i = h.live && (a = 1 || 8 ≤ ageAt j t)) = true

abbrev allowSecond (a c : ℕ) :=
  ((c = 1 || 8 ≤ ageAt j t) && (if a = c then 1 else 0) < (P c).card) = true

def available (idle : D → Prop) (one : ℕ → Fin n → D → Prop)
    (two : ℕ → ℕ → Fin n → Fin n → D → Prop) (d : D) :=
  (allowIdle h mode ∧ idle d) ∨
  ∃ a ∈ range 2, (P a).card ≠ 0 ∧
    ((allowDirect j t a ∧ ∃ l ∈ P a, one a l d) ∨
    (allowFirst j t h i a ∧ ∃ c ∈ range 2,
      allowSecond j t P a c ∧ pairTest P a c (two a c) d))

theorem fund_choices (idle : D → Prop) (one : ℕ → Fin n → D → Prop)
    (two : ℕ → ℕ → Fin n → Fin n → D → Prop)
    (none : allowIdle h mode → Funds R cost U w idle (noFresh j t h i mode f))
    (direct : ∀ a ∈ range 2, allowDirect j t a →
      Funds R cost U w (fun d => ∃ l ∈ P a, one a l d)
        (directLanes j t rate h i mode f P used a))
    (pair : ∀ a ∈ range 2, allowFirst j t h i a → ∀ c ∈ range 2,
      allowSecond j t P a c → Funds R cost U w (pairTest P a c (two a c))
        (pairLanes j t rate h i mode f P used a c))
    (cover : ∀ d ∈ U, available j t h i mode P idle one two d) :
    Pays R cost U (w * laneChoices j t rate h i mode f P used) := by
  classical
  refine Funds.finish (A:=available j t h i mode P idle one two) ?_ cover
  unfold available laneChoices
  apply Funds.add
  · by_cases h0 : allowIdle h mode
    · rw [show (fun d => allowIdle h mode ∧ idle d) = idle from
        funext fun d => propext ⟨And.right,fun m => ⟨h0,m⟩⟩]
      exact none h0
    · have z : noFresh j t h i mode f = 0 := by
        unfold noFresh
        exact if_neg h0
      simp only [h0,false_and,z,Funds,mul_zero]
      simp
      exact Pays.empty le_rfl
  · refine Funds.sum (range 2) (fun a d => (P a).card ≠ 0 ∧
        ((allowDirect j t a ∧ ∃ l ∈ P a, one a l d) ∨
        (allowFirst j t h i a ∧ ∃ c ∈ range 2,
          allowSecond j t P a c ∧ pairTest P a c (two a c) d))) _ ?_
    intro a ma
    rw [←ite_not]
    refine Funds.gate _ _ _ (fun _ => ?_)
    apply Funds.add
    · exact Funds.gate _ _ _ (direct a ma)
    · refine Funds.gate _ _ _ (fun ha => ?_)
      refine Funds.sum (range 2) (fun c d => allowSecond j t P a c ∧
        pairTest P a c (two a c) d) _ ?_
      intro c mc
      exact Funds.gate _ _ _ (pair a ma ha c mc)

#print axioms fund_choices
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
