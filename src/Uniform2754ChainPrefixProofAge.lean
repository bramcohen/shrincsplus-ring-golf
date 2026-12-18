import Uniform2754ChainPrefixProofPile
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b u : ℕ} {g : Fin n → Status}

def quoteRate (a t v : ℕ) : Half :=
  (if a=2 ∧ t≠2 then 0 else (v:ℚ)/2048,(v:ℚ)/2048)

def tickets (g : Fin n → Status) (u b : ℕ) (j : Fin n) := price (g j) u b

theorem posRate (g : Fin n → Status) (u b : ℕ) (j : Fin n) : 0 ≤ tickets g u b j :=
  ⟨rateNonneg _ _ _ _,rateNonneg _ _ _ _⟩

theorem maxRate (hu : Width u) (hb : b<11) (h : Restrict b g) (j : Fin n) (d : Bool) :
    sideRate (g j) u b (some d) ≤ Paired.gate u b d (ageAt b (g j)) (badge (g j)) := by
  have z := h.1 j
  have y := (legalAge z).1
  rw [sideRate]
  split
  · rename_i q
    rw [y.mpr q];norm_num [Paired.gate,enter]
  rename_i q
  simpa only [Paired.gate,tariff,if_neg (mt y.mp q)] using tariffRate hu hb z (if d then 2 else 0)

theorem byAge (hu : Width u) (hb : b<11) (h : Limit4 b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (j : Fin n) (hj : ageAt b (g j)=a ∨ a=3 ∧ ageAt b (g j)=4) :
    tickets g u b j ≤ quoteRate a t (budget t) ∧
      (badge (g j)=1 ∨ ageAt b (g j)=4 → tickets g u b j ≤ quoteRate a t 1) := by
  have c := maxRate hu hb h.1 j false
  have d := maxRate hu hb h.1 j true
  have l := flatTop hu hb
  have tag := (legalAge (h.1.1 j)).2
  have ne := h.2 j
  have e := cov j
  unfold tickets price
  generalize ageAt b (g j)=r at *
  generalize badge (g j)=s at *
  rcases hj with eq|⟨ea,er⟩
  · subst r
    have f := e rfl
    have tt : s=1 ∨ s=4 := by omega
    rcases ha with rfl|rfl <;> interval_cases t <;> rcases tt with rfl|rfl <;>
      norm_num [budget,Paired.gate,enter,quoteRate,Prod.mk_le_mk] at c d ⊢ <;> norm_num [budget] at f <;>
      (repeat' apply And.intro) <;> linarith
  · subst a; subst r
    norm_num [Paired.gate] at c d
    interval_cases t <;> norm_num [budget,quoteRate,Prod.mk_le_mk] <;> (repeat' apply And.intro) <;> linarith
#print axioms byAge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
