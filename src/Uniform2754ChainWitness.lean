import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/- Executable integer certificates for Length.Plan in
   Uniform2754ChainCompactWindowPlan. Prices are scaled Nat tables:
   p v c = P v c / SP and f v d m = F v d m / SF. A certificate is a tree of
   nodes (v,d,m,F,tag), each checked once by `check`. Soundness is stated for
   any predicate closed under the four Plan rules, so this file needs only
   Mathlib. -/
namespace Uniform2754.ChainWitness
open Finset

/-- Node fields are v, d, m, the scaled price F and the branch tag:
    1 waive, 2 empty, 3 split, s+4 shift by s. 0 means absent. -/
inductive Tab where
  | leaf
  | node (v d m F tag : ℕ) (l r : Tab)

def key (v d m : ℕ) : ℕ := Nat.pair v (Nat.pair d m)

theorem key_inj {v d m v' d' m' : ℕ} (h : key v d m = key v' d' m') :
    v = v' ∧ d = d' ∧ m = m' := by
  unfold key at h
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨c,e⟩ := Nat.pair_eq_pair.mp b
  exact ⟨a,c,e⟩

/-- Search ordered by key. A tree that is not ordered can only miss entries. -/
def Tab.find : Tab → ℕ → Option (ℕ × ℕ)
  | .leaf, _ => none
  | .node v d m F g l r, k =>
    if k = key v d m then some (F,g)
    else if k < key v d m then l.find k else r.find k

def Tab.all (P : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Tab → Bool
  | .leaf => true
  | .node v d m F g l r => P v d m F g && l.all P && r.all P

def Tab.price (t : Tab) (v d m : ℕ) : ℕ := ((t.find (key v d m)).map Prod.fst).getD 0
def Tab.tag (t : Tab) (v d m : ℕ) : ℕ := ((t.find (key v d m)).map Prod.snd).getD 0

theorem Tab.find_all {P : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {v d m F g : ℕ} :
    ∀ t : Tab, t.all P = true → t.find (key v d m) = some (F,g) → P v d m F g = true
  | .leaf, _, h => by simp [Tab.find] at h
  | .node v' d' m' F' g' l r, ha, h => by
    simp only [Tab.all, Bool.and_eq_true] at ha
    unfold Tab.find at h
    split_ifs at h with e e'
    · obtain ⟨rfl,rfl,rfl⟩ := key_inj e
      cases h
      exact ha.1.1
    · exact find_all l ha.1.2 h
    · exact find_all r ha.2 h

/-- A book splits a certificate by layer: layer v holds the nodes with first index v.
    A single tree is the constant book. -/
def bookPrice (L : ℕ → Tab) (v d m : ℕ) : ℕ := (L v).price v d m
def bookTag (L : ℕ → Tab) (v d m : ℕ) : ℕ := (L v).tag v d m

/-- Weighted children of a shift, indexed from depth d. -/
def shiftSum (P : ℕ → ℕ → ℕ) (L : ℕ → Tab) (v d m s : ℕ) : ℕ :=
  ∑ i ∈ range (9-d), (min m (2^(10-(d+i))) - s) *
    (P v (d+i) * bookPrice L (v-1) d (m-2^(10-(d+i))))

def nodeOK (P : ℕ → ℕ → ℕ) (SP SF : ℕ) (L : ℕ → Tab) (v d m F : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => Nat.ble SF F
  | 2 => Nat.blt (v*2^(10-d)) m
  | 3 => Nat.ble 1 v && Nat.blt d 9 && bookTag L v (d+1) m != 0 &&
      bookTag L (v-1) d (m-2^(10-d)) != 0 &&
      Nat.ble (bookPrice L v (d+1) m * SP + P v d * bookPrice L (v-1) d (m-2^(10-d))) (F * SP)
  | s+4 => Nat.ble 1 v && Nat.ble 2 s && Nat.blt (v*s) m &&
      (List.range (9-d)).all (fun i => bookTag L (v-1) d (m-2^(10-(d+i))) != 0) &&
      Nat.ble (shiftSum P L v d m s) ((m-v*s) * F * SP)

def check (P : ℕ → ℕ → ℕ) (SP SF : ℕ) (t : Tab) : Bool :=
  Nat.blt 0 SP && Nat.blt 0 SF && t.all (fun v d m F g => nodeOK P SP SF (fun _ => t) v d m F g)

def pq (P : ℕ → ℕ → ℕ) (SP : ℕ) (v c : ℕ) : ℚ := (P v c : ℚ) / SP
def fq (t : Tab) (SF : ℕ) (v d m : ℕ) : ℚ := (t.price v d m : ℚ) / SF
def fb (L : ℕ → Tab) (SF : ℕ) (v d m : ℕ) : ℚ := (bookPrice L v d m : ℚ) / SF

/-- The four constructors of Length.Plan, for an arbitrary predicate. -/
structure Rules (Q : ℕ → ℕ → ℕ → Prop) (p : ℕ → ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) : Prop where
  waive : ∀ {v d m}, 1 ≤ f v d m → Q v d m
  empty : ∀ {v d m}, v*2^(10-d) < m → Q v d m
  split : ∀ {v d m}, d < 9 → Q v (d+1) m → Q (v-1) d (m-2^(10-d)) →
    f v (d+1) m + p v d * f (v-1) d (m-2^(10-d)) ≤ f v d m → Q v d m
  shift : ∀ {v d m s}, 2 ≤ s → v*s < m → (∀ c ∈ Ico d 9, Q (v-1) d (m-2^(10-c))) →
    (∑ c ∈ Ico d 9, ((min m (2^(10-c))-s:ℕ):ℚ) * (p v c * f (v-1) d (m-2^(10-c)))) ≤
      ((m-v*s:ℕ):ℚ) * f v d m → Q v d m

variable {P : ℕ → ℕ → ℕ} {SP SF : ℕ}

/-- Every layer checked: each node's local test refers only to the book. -/
def LayersOK (P : ℕ → ℕ → ℕ) (SP SF : ℕ) (L : ℕ → Tab) : Prop :=
  ∀ v, (L v).all (fun v' d m F g => nodeOK P SP SF L v' d m F g) = true

theorem book_local {L : ℕ → Tab} (hL : LayersOK P SP SF L) {v d m : ℕ}
    (g : bookTag L v d m ≠ 0) :
    nodeOK P SP SF L v d m (bookPrice L v d m) (bookTag L v d m) = true := by
  unfold bookTag Tab.tag at g
  unfold bookPrice bookTag Tab.price Tab.tag
  cases e : (L v).find (key v d m) with
  | none => simp [e] at g
  | some x => simpa [e] using Tab.find_all (L v) (hL v) e

theorem shift_cast (P : ℕ → ℕ → ℕ) (L : ℕ → Tab) (SP SF v d m s : ℕ) (hp : (0:ℚ) < SP)
    (hf : (0:ℚ) < SF) :
    (∑ c ∈ Ico d 9, ((min m (2^(10-c))-s:ℕ):ℚ) *
      (pq P SP v c * fb L SF (v-1) d (m-2^(10-c)))) =
      (shiftSum P L v d m s : ℚ) / (SP * SF) := by
  unfold shiftSum pq fb
  rw [sum_Ico_eq_sum_range, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

/-- Every tagged node of a checked book satisfies Q. -/
theorem soundBook {Q : ℕ → ℕ → ℕ → Prop} {L : ℕ → Tab} (hp : (0:ℚ) < SP) (hf : (0:ℚ) < SF)
    (hL : LayersOK P SP SF L) (R : Rules Q (pq P SP) (fb L SF)) :
    ∀ v d m, bookTag L v d m ≠ 0 → Q v d m := by
  suffices H : ∀ n v d m, v*10+(10-d) = n → bookTag L v d m ≠ 0 → Q v d m from
    fun v d m => H _ v d m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v d m hn g
  have H := book_local hL g
  generalize ht : bookTag L v d m = tag at g H
  match tag, g, H with
  | 0, g, _ => exact absurd rfl g
  | 1, _, L =>
    apply R.waive
    unfold fb
    rw [one_le_div hf]
    exact_mod_cast Nat.ble_eq.mp L
  | 2, _, L => exact R.empty (Nat.blt_eq.mp L)
  | 3, _, L =>
    simp only [nodeOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, bne_iff_ne, ne_eq] at L
    obtain ⟨⟨⟨⟨hv,hd⟩,h1⟩,h2⟩,pay⟩ := L
    refine R.split hd (ih _ (by omega) v (d+1) m rfl h1)
      (ih _ (by omega) (v-1) d _ rfl h2) ?_
    unfold pq fb
    have pay' : (bookPrice L v (d+1) m * SP + P v d * bookPrice L (v-1) d (m-2^(10-d)) : ℚ) ≤
        bookPrice L v d m * SP := by exact_mod_cast pay
    have e : (bookPrice L v (d+1) m : ℚ) / SF + P v d / SP * (bookPrice L (v-1) d (m-2^(10-d)) / SF) =
        (bookPrice L v (d+1) m * SP + P v d * bookPrice L (v-1) d (m-2^(10-d))) / (SP * SF) := by
      field_simp
    rw [e, div_le_iff₀ (mul_pos hp hf)]
    refine pay'.trans (le_of_eq ?_)
    field_simp
  | s+4, _, L =>
    simp only [nodeOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
      List.mem_range, bne_iff_ne, ne_eq] at L
    obtain ⟨⟨⟨⟨hv,hs⟩,hm⟩,kids⟩,pay⟩ := L
    refine R.shift hs hm (fun c hc => ?_) ?_
    · obtain ⟨c1,c2⟩ := mem_Ico.mp hc
      have := kids (c-d) (by omega)
      rw [show d+(c-d) = c by omega] at this
      exact ih _ (by omega) (v-1) d _ rfl this
    · rw [shift_cast P L SP SF v d m s hp hf, div_le_iff₀ (mul_pos hp hf)]
      unfold fb
      have pay' : (shiftSum P L v d m s : ℚ) ≤ ((m-v*s:ℕ):ℚ) * bookPrice L v d m * SP := by
        exact_mod_cast pay
      calc (shiftSum P L v d m s : ℚ) ≤ ((m-v*s:ℕ):ℚ) * bookPrice L v d m * SP := pay'
        _ = ((m-v*s:ℕ):ℚ) * (bookPrice L v d m / SF) * (SP * SF) := by field_simp

/-- Every tagged node of a checked tree satisfies Q. -/
theorem sound {Q : ℕ → ℕ → ℕ → Prop} {t : Tab} (h : check P SP SF t = true)
    (R : Rules Q (pq P SP) (fq t SF)) : ∀ v d m, t.tag v d m ≠ 0 → Q v d m := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
  exact soundBook (L := fun _ => t) (by exact_mod_cast h.1.1) (by exact_mod_cast h.1.2)
    (fun _ => h.2) R

end Uniform2754.ChainWitness
