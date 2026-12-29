import SignLogOrders2752
import Uniform2752JoinTails
import Uniform2752LowClash
import Uniform2754Shortage

/-! See docs/reduction/SignLogOrders2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolfCandidate.Match
open Uniform2754.Shortage (short profile loss bill bill16 bill32 bill64)
open Uniform2752.JoinTails (Fixed Site exponent)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {Ω : Type} [Fintype Ω]

/-- A test on slots in a product representation of the nondraw table. -/
def Projected {T : Type} (bad : Ω → Prop) (test : T → Prop) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (e : Ω ≃ T × P),
    ∀ x, bad x → test (e x).1

theorem Projected.le {T : Type} [Fintype T] {bad : Ω → Prop} {test : T → Prop}
    (h : Projected bad test) : pr bad ≤ pr test := by
  obtain ⟨P, fp, np, e, cover⟩ := h
  letI : Fintype P := fp
  letI : Nonempty P := np
  exact (pr_mono cover).trans ((pr_equiv e (fun z => test z.1)).trans (pr_fst test)).le

def Join (bad : Ω → Prop) (b m n : ℕ) : Prop :=
  ∃ (a : ℕ) (l r : Finset (Fin a)), Disjoint l r ∧ m ≤ #l ∧ m ≤ #r ∧
    Projected bad (fun t : Fin a → Fin (2^b) => cntS id l r t < n)

theorem Join.bound {bad : Ω → Prop} {b m n : ℕ} (h : Join bad b m n) :
    pr bad ≤ short b m n := by
  obtain ⟨a, l, r, sep, hl, hr, cover⟩ := h
  letI : Nonempty (Fin (2^b)) := ⟨⟨0, by positivity⟩⟩
  exact cover.le.trans (pr_cntS_le id (by intro z; simp [Finset.filter_eq']) l r sep hl hr)

/-- Each side covers its own subtree. No independence between subtrees is used. -/
inductive Owner : ℕ → List (ℕ × ℕ) → (Ω → Prop) → Prop where
  | empty (n : ℕ) (bad : Ω → Prop) (clear : ∀ x, ¬ bad x) : Owner n [] bad
  | node {n b m : ℕ} {xs : List (ℕ × ℕ)} {bad here l r : Ω → Prop}
      (cover : ∀ x, bad x → here x ∨ l x ∨ r x)
      (top : Join here b m n) (left : Owner m xs l) (right : Owner m xs r) :
      Owner n ((b,m)::xs) bad

theorem Owner.bound {bad : Ω → Prop} {n : ℕ} {xs : List (ℕ × ℕ)}
    (h : Owner n xs bad) : pr bad ≤ loss n xs := by
  induction h with
  | empty n bad clear => simp [pr, clear, loss]
  | node cover top left right ihl ihr =>
    refine (pr_mono cover).trans ((pr_or _ _).trans ?_)
    rw [loss, two_mul]
    exact add_le_add top.bound ((pr_or _ _).trans (add_le_add ihl ihr))

def Repeats (bad : Ω → Prop) : Prop :=
  ∃ (a : ℕ) (pairs : Finset (Fin a × Fin a)), #pairs ≤ 2^30 ∧
    (∀ p ∈ pairs, p.1 ≠ p.2) ∧
    Projected bad (fun t : Fin a → Fin (2^119) => ∃ p ∈ pairs, t p.2 = t p.1)

theorem Repeats.bound {bad : Ω → Prop} (h : Repeats bad) : pr bad ≤ 1 / 2^89 := by
  obtain ⟨a, pairs, small, sep, cover⟩ := h
  have e : (#pairs : ℝ) ≤ 2^30 := by exact_mod_cast small
  refine cover.le.trans ((pr_exists pairs _ (1 / ((2^119 : ℕ) : ℝ))
    (fun p hp => LowClash.pairLow _ (by decide) _ _ (sep p hp))).trans ?_)
  push_cast
  exact (mul_le_mul_of_nonneg_right e (by positivity)).trans (by norm_num)

def Upper (i : Fin 3) (bad : Ω → Prop) : Prop :=
  ∃ (a : ℕ) (sites : Finset Site) (x : (j : sites) → Fixed i j.val.1 a),
    Projected bad (fun t : Fin a → Fin (2^120) => ∃ j, (x j).short t)

theorem Upper.bound {i : Fin 3} {bad : Ω → Prop} (h : Upper i bad) :
    pr bad ≤ 1 / 2^(exponent i - 8) := by
  obtain ⟨a, sites, x, cover⟩ := h
  exact cover.le.trans (Fixed.any_short_le sites x (by decide))

variable {root : Ω → Root} {E R : Ω → Prop}

theorem owner_small {u : ℕ} (w : u = 16 ∨ u = 32 ∨ u = 64)
    (old : Owner 722181 (profile u) E) (rep : Repeats R)
    (cover : ∀ z, ¬ (root z).Good 0 → E z ∨ R z) :
    pr (fun z => ¬ (root z).Good 0) ≤ (Uniform2753.CountScreen.Rates.loss 0 : ℝ) := by
  have price : bill u ≤ 39 / 2^36 := by
    rcases w with rfl | rfl | rfl
    · exact bill16
    · exact bill32.trans (by norm_num)
    · exact bill64.trans (by norm_num)
  have low : loss 722181 (profile u) ≤ bill u := by
    unfold bill
    exact le_add_of_nonneg_right (by positivity)
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add (old.bound.trans (low.trans price)) rep.bound).trans ?_))
  norm_num [Uniform2753.CountScreen.Rates.loss]

theorem upper_small (i : Fin 3) (old : Upper i E) (rep : Repeats R)
    (cover : ∀ z, ¬ (root z).Good i.succ → E z ∨ R z) :
    pr (fun z => ¬ (root z).Good i.succ) ≤
      (Uniform2753.CountScreen.Rates.loss i.succ.val : ℝ) := by
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add old.bound rep.bound).trans ?_))
  fin_cases i <;> norm_num [exponent, Uniform2753.CountScreen.Rates.loss]

end
end Uniform2752.GiveUp.LogRows.Orders
