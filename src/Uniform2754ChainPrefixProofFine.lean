import Uniform2754ChainPrefixProofMixed
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Fine
variable {u b : ℕ} {g : Fin n → Status}
def quoteRate (a _t v : ℕ) : Half :=
  (if a=2 ∧ v≠4 then 0 else (v:ℚ)/2048,if a=3 then 1/2048 else (v:ℚ)/2048)

def group (a t cnt : ℕ) := stack (quoteRate a t 1) (quoteRate a t (budget t)) cnt

theorem groupSafe (a t cnt : ℕ) : Safe (group a t cnt) := by
  have pos (v : ℕ) : 0 ≤ quoteRate a t v := by
    unfold quoteRate
    constructor
    · change (0:ℚ) ≤ if a=2 ∧ v≠4 then 0 else (v:ℚ)/2048
      split <;> positivity
    · change (0:ℚ) ≤ if a=3 then 1/2048 else (v:ℚ)/2048
      split <;> positivity
  intro x hx
  cases cnt with
  | zero => simp [group,stack] at hx
  | succ n =>
    simp only [group,stack,List.mem_cons,List.mem_replicate] at hx
    rcases hx with rfl | ⟨_,rfl⟩ <;> exact pos _

theorem byAge (hu : Width u) (hb : b<11) (h : Unique b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (j : Fin n) (hj : ageAt b (g j)=a ∨ a=3 ∧ ageAt b (g j)=4) :
    tickets g u b j ≤ quoteRate a t (budget t) ∧
      (badge (g j)=1 ∨ ageAt b (g j)=4 → tickets g u b j ≤ quoteRate a t 1) := by
  have c := maxRate hu hb h.1 j false
  have d := maxRate hu hb h.1 j true
  have l := flatTop hu hb
  have tag := (legalAge (h.1.1 j)).2
  have e := cov j
  unfold tickets price
  generalize ageAt b (g j)=r at *
  generalize badge (g j)=s at *
  rcases hj with eq|⟨ea,er⟩
  · subst r
    have f := e rfl
    rcases ha with rfl|rfl <;> interval_cases t <;> rcases tag with rfl|rfl|rfl <;>
      norm_num [budget,Paired.gate,enter,quoteRate,Prod.mk_le_mk] at c d ⊢ <;> norm_num [budget] at f <;>
      (repeat' apply And.intro) <;> linarith
  · subst a; subst r
    norm_num [Paired.gate] at c d
    interval_cases t <;> norm_num [budget,quoteRate,Prod.mk_le_mk] <;> (repeat' apply And.intro) <;> linarith
theorem grouped (hu : Width u) (hb : b<11) (h : Unique b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (S : Finset (Fin n)) (ages : ∀ i ∈ S, ageAt b (g i)=a ∨ a=3 ∧ ageAt b (g i)=4) :
    Below (S.toList.map (tickets g u b)) (group a t S.card) := by
  have e (i) (hi : i ∈ S) := byAge hu hb h a t ha ht cov i (ages i hi)
  refine pile _ (posRate g u b) S _ _ (fun i hi => (e i hi).1) ?_
  have special (i) (hi : i ∈ S) (f : ¬ tickets g u b i ≤ quoteRate a t 1) :
      ageAt b (g i) = a ∧ badge (g i) ≠ 1 := by
    have s := mt (e i hi).2 f
    have r := (legalAge (h.1.1 i)).2
    have y := ages i hi
    omega
  intro i hi f j hj f'
  obtain ⟨ai,bi⟩ := special i hi f
  obtain ⟨aj,bj⟩ := special j hj f'
  exact h.2 i j (by omega) (ai.trans aj.symm) bi bj



#print axioms grouped
end Mixed.Fine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
