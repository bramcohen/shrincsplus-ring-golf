import SignLogOrders2752
import Uniform2752JoinTails
import Uniform2752LowClash
import Uniform2754Shortage
import Uniform2752CapsRedesign
namespace Uniform2752.GiveUp.LogRows.Orders
noncomputable section
open ShrincsGolfCandidate.Match
open Uniform2754.Shortage (short profile loss bill bill16 bill32 bill64)
open Uniform2752.JoinTails (Fixed Site exponent)
open Finset
open scoped Classical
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
noncomputable section
open ShrincsGolfCandidate.Match
open Uniform2754.Shortage (loss short)
open Uniform2752.JoinTails (residueDraw residueDraw_at incomplete_coord)
open Uniform2752.CapsRedesign
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {Ω : Type} [Fintype Ω]

def extraOwner (u : ℕ) : List (ℕ × ℕ) :=
  [(7,12250),(9,2640),(9,1250),if u = 16 then (8,616) else (4,162)]

theorem owner_extra {u : ℕ} {g : Ω → Prop} (h : Owner 1150000 (extraOwner u) g) :
    pr g ≤ 1 / 8192 := by
  refine h.bound.trans ?_
  by_cases e : u = 16
  · simp only [extraOwner, if_pos e, loss, short, mul_zero, add_zero]
    have t := joinO0
    have a := joinO1
    have b := joinO2
    have c := joinO3
    change pT (Fin 128) 12250 12250 1150000 + 2 *
      (pT (Fin 512) 2640 2640 12250 + 2 *
        (pT (Fin 512) 1250 1250 2640 + 2 * pT (Fin 256) 616 616 1250)) ≤ 1 / 8192
    norm_num at t a b c
    linarith
  · simp only [extraOwner, if_neg e, loss, short, mul_zero, add_zero]
    have t := joinO0
    have a := joinO1
    have b := joinO2
    have c := joinO4
    change pT (Fin 128) 12250 12250 1150000 + 2 *
      (pT (Fin 512) 2640 2640 12250 + 2 *
        (pT (Fin 512) 1250 1250 2640 + 2 * pT (Fin 16) 162 162 1250)) ≤ 1 / 8192
    norm_num at t a b c
    linarith

variable {a N : ℕ} (I J : Finset (Fin a))

def incomplete (t : Fin a → Fin N) :=
  ∃ j ∈ I ∪ J, ¬ (t j).val / 124 < N / 124

def miss124 (t : Fin a → Fin N) :=
  cntS (fun v : Fin N => v.val % 124) I J t < 1100000

theorem complete_bound (hN : 0 < N) (sep : Disjoint I J)
    (hl : #I = 11800) (hr : #J = 11800) :
    pr (fun t : Fin a → Fin N => ¬ incomplete I J t ∧ miss124 I J t) ≤
      pT (Fin 124) 11800 11800 1100000 := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let e : Equiv.Perm ((Fin a → Fin N) × (Fin a → Fin 124)) :=
    (residueDraw 0 0 hN I J).split
  let bad := fun z : Fin a → Fin 124 => cntS id I J z < 1100000
  have bound : pr bad ≤ pT (Fin 124) 11800 11800 1100000 :=
    pr_cntS_le id (by intro z; simp [Finset.filter_eq']) I J sep hl.ge hr.ge
  rw [← pr_fst (Ω' := Fin a → Fin 124)]
  refine (pr_mono (Q := fun w => bad (e w).2) ?_).trans
    (((pr_equiv e (fun w => bad w.2)).trans (pr_snd bad)).le.trans bound)
  rintro ⟨t,z⟩ ⟨ok,low⟩
  have eq (j : Fin a) (hj : j ∈ I ∪ J) :
      ((e (t,z)).2 j).val = (t j).val % 124 :=
    residueDraw_at 0 0 hN I J t z j (of_not_not fun h => ok ⟨j,hj,h⟩)
  refine lt_of_le_of_lt (card_le_card ?_) low
  intro p hp
  obtain ⟨pair, same⟩ := mem_filter.mp hp
  obtain ⟨l, r⟩ := mem_product.mp pair
  refine mem_filter.mpr ⟨pair, ?_⟩
  change (t p.1).val % 124 = (t p.2).val % 124
  rw [← eq _ (mem_union_left _ l), ← eq _ (mem_union_right _ r)]
  exact congrArg Fin.val same

theorem root_bound (hN : 0 < N) (sep : Disjoint I J)
    (hl : #I = 11800) (hr : #J = 11800) :
    pr (miss124 (N := N) I J) ≤
      pT (Fin 124) 11800 11800 1100000 + 23600 * 124 / N := by
  have h : pr (incomplete (N := N) I J) ≤ 23600 * 124 / N := by
    have size : #(I ∪ J) = 23600 := by rw [card_union_of_disjoint sep, hl, hr]
    refine (pr_exists (I ∪ J)
      (fun j (t : Fin a → Fin N) => ¬ (t j).val / 124 < N / 124)
      _ fun j _ => incomplete_coord hN (by decide : 0 < 124) j).trans ?_
    rw [size]
    push_cast
    exact le_of_eq (by ring)
  refine (pr_mono ?_).trans ((pr_or _ _).trans
    (add_le_add (complete_bound I J hN sep hl hr) h))
  intro t fail
  by_cases endBlock : incomplete I J t
  · exact Or.inr endBlock
  · exact Or.inl ⟨endBlock, fail⟩

def extraHT : List (ℕ × ℕ) := [(9,2540),(9,1214)]

theorem ht0_extra {g here l r : Ω → Prop}
    (cover : ∀ x, g x → here x ∨ l x ∨ r x)
    (sep : Disjoint I J) (hl : #I = 11800) (hr : #J = 11800)
    (top : Projected here (miss124 (N := 2^120) I J))
    (left : Owner 11800 extraHT l) (right : Owner 11800 extraHT r) :
    pr g ≤ 1 / 8192 := by
  have h := top.le.trans (root_bound I J (by decide) sep hl hr)
  refine (pr_mono cover).trans ((pr_or _ _).trans
    ((add_le_add h ((pr_or _ _).trans (add_le_add left.bound right.bound))).trans ?_))
  simp only [extraHT, loss, short, mul_zero, add_zero]
  let pair := pT (Fin 512) 2540 2540 11800 + 2 * pT (Fin 512) 1214 1214 2540
  change pT (Fin 124) 11800 11800 1100000 + 23600 * 124 / ↑((2:ℕ)^120) +
    (pair + pair) ≤ 1 / 8192
  unfold pair
  norm_num
  have b := ht0_joins
  norm_num at b
  linarith
end
end Uniform2752.GiveUp.LogRows.Orders
