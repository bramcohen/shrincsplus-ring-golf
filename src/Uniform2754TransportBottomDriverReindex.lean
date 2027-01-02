import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Uniform2754Menu
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Uniform2754.Compiler.Exchange
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {C Y : Type} [DecidableEq C] {n : ℕ}

abbrev State (C Y : Type) (n : ℕ) := (C → Y) × (Fin n → Y)

structure Schedule (C Y : Type) (n : ℕ) where
  key : (Fin n → Y) → Fin n → Option C
  before : ∀ d e i, (∀ j, j.val < i.val → d j = e j) → key d i = key e i
  distinct : ∀ d i j k, key d i = some k → key d j = some k → i = j

variable (p : Schedule C Y n) (i : Fin n) (z : State C Y n)
def exchange : State C Y n :=
  match p.key z.2 i with
  | none => z
  | some k => (Function.update z.1 k (z.2 i),Function.update z.2 i (z.1 k))

theorem earlier (j : Fin n) (lt : j.val < i.val) : (exchange p i z).2 j = z.2 j := by
  have ne : j ≠ i := by intro h; subst j; omega
  unfold exchange
  split
  · rfl
  exact Function.update_of_ne ne _ _

theorem involution : Function.Involutive (exchange p i) := by
  intro s
  have h := p.before (exchange p i s).2 s.2 i (earlier p i s)
  unfold exchange at h ⊢
  rw [h]
  rcases s with ⟨t,d⟩
  simp only
  cases e : p.key d i <;> simp

def pass : ℕ → State C Y n → State C Y n
  | 0, s => s
  | j+1, s =>
    if h : j < n then pass j (exchange p ⟨j,h⟩ s) else pass j s

theorem injective (j : ℕ) : Function.Injective (pass p j) := by
  induction j with
  | zero => exact Function.injective_id
  | succ j ih =>
    intro s t eq
    rw [pass,pass] at eq
    split at eq
    · rename_i hj
      exact (involution p ⟨j,hj⟩).injective (ih eq)
    exact ih eq

theorem spared (j : ℕ) (k : C)
    (unused : ∀ l : Fin n, l.val < j → p.key z.2 l ≠ some k) :
    (pass p j z).1 k = z.1 k := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [pass]
    split
    · rename_i hj
      let i : Fin n := ⟨j,hj⟩
      have eq : (exchange p i z).1 k = z.1 k := by
        have ne := unused i (Nat.lt_succ_self j)
        unfold exchange
        split
        · rfl
        rename_i c hc
        exact Function.update_of_ne (show k ≠ c from fun h => ne (hc.trans (congrArg some h.symm))) _ _
      refine (ih _ ?_).trans eq
      intro l hl
      rw [p.before _ z.2 l (fun r hr => earlier p i z r (lt_trans hr hl))]
      exact unused l (by omega)
    exact ih z (fun l hl => unused l (by omega))

theorem installed (j : ℕ) (k : C) (lt : i.val < j) (h : p.key z.2 i = some k) :
    (pass p j z).1 k = z.2 i := by
  induction j generalizing z with
  | zero => omega
  | succ j ih =>
    rw [pass]
    split
    · rename_i hj
      let l : Fin n := ⟨j,hj⟩
      by_cases eq : i = l
      · subst i
        refine (spared p (exchange p l z) j k ?_).trans ?_
        · intro r hr he
          rw [p.before _ z.2 r (fun m hm => earlier p l z m (lt_trans hm hr))] at he
          have er := p.distinct _ _ _ _ he h
          change r = l at er
          subst r
          exact lt_irrefl j hr
        unfold exchange
        rw [h]
        exact Function.update_self ..
      have hi : i.val < j := by
        by_contra! ng
        exact eq (Fin.ext (show i.val = j by omega))
      refine (ih _ hi ?_).trans (earlier p l z i hi)
      rw [p.before _ z.2 i (fun m hm => earlier p l z m (lt_trans hm hi)),h]
    exact ih _ (by omega) h
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {C Y : Type} [DecidableEq C] {n : ℕ}
variable (s : Finset (C → Y)) (p : (C → Y) → Schedule C Y n)

def move (z : State C Y n) := pass (p z.1) n z

def OpenOn : Prop :=
  ∀ T ∈ s, ∀ U, (∀ k, (∀ d i, (p T).key d i ≠ some k) → U k = T k) → U ∈ s ∧ p U = p T

theorem maintained (safe : OpenOn s p) (z : State C Y n) (h : z.1 ∈ s) :
    (move p z).1 ∈ s ∧ p (move p z).1 = p z.1 :=
  safe _ h _ (fun k hk => spared (p z.1) z n k (fun i _ => hk z.2 i))

variable [Fintype Y]

theorem reindex (safe : OpenOn s p) (reward : State C Y n → ℚ) :
    (∑ T ∈ s, ∑ d, reward (T,d)) = ∑ T ∈ s, ∑ d, reward (move p (T,d)) := by
  let active := s ×ˢ (univ : Finset (Fin n → Y))
  have inj : Set.InjOn (move p) ↑active := by
    intro x hx y hy he
    have a := (maintained s p safe x (mem_product.mp hx).1).2
    have b := (maintained s p safe y (mem_product.mp hy).1).2
    rw [he,b] at a
    unfold move at he
    rw [a] at he
    exact injective _ _ he
  have sub : active.image (move p) ⊆ active := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(maintained s p safe z (mem_product.mp hz).1).1,mem_univ _⟩
  have eq : active.image (move p) = active :=
    eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have e := sum_image (f:=reward) inj
  rw [eq] at e
  simpa only [active,sum_product] using e

theorem compare (safe : OpenOn s p) (reward : (C → Y) → ℚ) (bill : State C Y n → ℚ)
    (cover : ∀ T ∈ s, ∀ d, ∀ U ∈ s,
      (∀ k, (∀ i, (p T).key d i ≠ some k) → U k = T k) →
      (∀ i k, (p T).key d i = some k → U k = d i) →
      reward U ≤ bill (T,d)) :
    (∑ T ∈ s, ∑ _d : Fin n → Y, reward T) ≤ ∑ T ∈ s, ∑ d, bill (T,d) := by
  refine le_trans (reindex s p safe (fun z => reward z.1)).le ?_
  refine sum_le_sum fun T hT => sum_le_sum fun d _ => ?_
  exact cover T hT d _ (maintained s p safe (T,d) hT).1
    (fun k hk => spared (p T) (T,d) n k (fun i _ => hk i))
    (fun i k h => installed (p T) i (T,d) n k i.isLt h)
end
end Uniform2754.Compiler.Exchange
