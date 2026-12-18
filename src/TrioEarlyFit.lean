import TrioEarlyMoment
import TrioEarlySets
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def flag (p : Prop) : ℚ := if p then 1 else 0
theorem bounds (p) : 0 ≤ flag p ∧ flag p ≤ 1 := by unfold flag; split <;> norm_num
theorem flagOr (p q : Prop) : flag (p ∨ q) ≤ flag p+flag q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [flag,hp,hq]
theorem atomImage (f : Draw → ℕ) (s : Finset ℕ) (inj : Function.Injective f)
    (P : Draw → Prop) (h : ∀ x, P x → f x ∈ s) :
    umean Draw (fun d => flag (P d)) ≤ s.card/2048 := by
  have c : (univ.filter P).card ≤ s.card :=
    card_le_card_of_injOn f (fun x hx => h x (mem_filter.mp hx).2) inj.injOn
  unfold umean flag
  simp only [sum_boole,Draw,Fintype.card_fin,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by norm_num)
variable {q : ℕ} (S : Finset (Fin q)) (r : Rates) (Z : Fin q → Draw → ℕ)
    (A T : ℕ → Prop) (N : ℕ → ℕ → Prop)
def potential (j : Fin q) (x : Batch q) :=
    T (Z j (x j)) ∧ ∃ k, k≠j ∧ N (Z j (x j)) (Z k (x k))
def model : Pool q where
  A j d := flag (A (Z j d))
  T j d := flag (T (Z j d))
  V j d := r.m*flag (A (Z j d) ∨ T (Z j d))
  F j x := flag (A (Z j (x j))) + flag (potential Z T N j x)
  E j k x := flag (T (Z j (x j)) ∧ N (Z j (x j)) (Z k (x k)))
theorem modelFit (nr : Sound r) (shape : r.m=1 ∨ r.m=2)
    (excl : ∀ j ∈ S, ∀ d, r.m=1 → A (Z j d) → T (Z j d) → False)
    (main : ∀ j ∈ S, umean Draw (fun d => flag (A (Z j d))) ≤ r.p)
    (raw : ∀ j ∈ S, umean Draw (fun d => r.m*flag (A (Z j d) ∨ T (Z j d))) ≤ r.raw)
    (alt : ∀ j ∈ S, umean Draw (fun d => flag (T (Z j d))) ≤ r.alt)
    (fix : ∀ j ∈ S, ∀ v, umean Draw (fun d => flag (T (Z j d) ∧ N (Z j d) v)) ≤ r.fixed)
    (other : ∀ k ∈ S, ∀ u, umean Draw (fun d => flag (N u (Z k d))) ≤ r.other) :
    Fits S r (model r Z A T N) := by
  refine ⟨nr,by rcases shape with h|h <;> linarith,main,raw,alt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj d
    exact ⟨(bounds _).1,mul_nonneg nr.m (bounds _).1,
      (mul_le_mul_of_nonneg_left (bounds _).2 nr.m).trans (mul_one _).le,(bounds _).1⟩
  · intro j hj x
    refine ⟨le_add_of_nonneg_right (bounds _).1,?_⟩
    have e := excl j hj (x j)
    have g : potential Z T N j x → T (Z j (x j)) := And.left
    simp only [model,flag]
    split_ifs <;> rcases shape with h|h <;> rw [h] <;> first | norm_num | grind
    all_goals grind
  · intro j hj x
    have e := excl j hj (x j)
    have g : potential Z T N j x → T (Z j (x j)) := And.left
    simp only [model,flag]
    split_ifs <;> rcases shape with h|h <;> rw [h] <;> norm_num
    all_goals grind
  · intro j hj x
    simp only [model,add_sub_cancel_left]
    have nn (k : Fin q) (_ : k ∈ univ.erase j) : 0 ≤ flag (T (Z j (x j)) ∧ N (Z j (x j)) (Z k (x k))) :=
      (bounds _).1
    by_cases h : potential Z T N j x
    · apply le_trans _ (single_le_sum nn (mem_erase.mpr ⟨h.2.choose_spec.1,mem_univ _⟩))
      simp [flag,h,h.1,h.2.choose_spec.2]
    simpa [flag,h] using sum_nonneg nn
  · exact fun _ _ _ _ _ => (bounds _).1
  · intro j hj k hk x
    have ne : k ≠ j := fun e => hk (e.symm ▸ hj)
    simpa only [model,Function.update_self,Function.update_of_ne ne] using fix j hj (Z k (x k))
  · intro j hj k hk ne x
    simp only [model,Function.update_self,Function.update_of_ne (Ne.symm ne)]
    by_cases t : T (Z j (x j))
    · simpa only [t,true_and,show flag (T (Z j (x j)))=1 by simp [flag,t],mul_one,
        show flag True=1 by simp [flag]] using other k hk (Z j (x j))
    simp [t,flag,umean_const]
#print axioms modelFit
end Early
end Window
end
end Short2755.Primary.TrioCross
