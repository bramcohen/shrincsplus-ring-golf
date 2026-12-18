import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
namespace Uniform2754.Compiler.Exchange
open Finset
open scoped Classical
noncomputable section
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

#print axioms installed
end
end Uniform2754.Compiler.Exchange

