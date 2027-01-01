import Uniform2752InteriorBandEntryFit
import Uniform2752InteriorBandCore

/-! JointCoreRowLists2752. The list and fibre sums behind the core row payment
(`M13`, `Uniform2752InteriorJointCoreRowPay`).

Hypotheses: none. Every statement is unconditional; the only inputs are the
arguments named in each statement.

- `fees_side`: one side of `fees` is the list sum of the matching entries.
- `core_rows`: every row `Core.core` returns has entering count below `C.k`.
- `core_le`: the core step weights, summed over the exits of one compressed
  bucket and scaled, are at most the matching side of the gathered fees.
- `fiber_le`: a sum over a finite set whose nonzero terms are separated by a key
  is at most the sum of a key bound over any set containing the keys. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.CoreRowLists
open Uniform2752InteriorBandValue Uniform2752InteriorBandMatrix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

/-- The left (`t = false`) or right (`t = true`) side of an allowance. -/
def side (a : Allowance) (t : Bool) : ℚ := if t then a.right else a.left

theorem side_plus (a b : Allowance) (t : Bool) : side (plus a b) t = side a t + side b t := by
  cases t <;> rfl

theorem side_zero (t : Bool) : side ⟨0, 0, 0⟩ t = 0 := by
  cases t <;> rfl

theorem side_rates_nonneg (den : ℕ) (m : Bool) (e : Entry) (t : Bool) :
    0 ≤ side (rates den m e) t := by
  cases m <;> cases t <;> simp only [side, rates, Bool.false_eq_true, if_false, if_true] <;>
    positivity

theorem fees_side (den h : ℕ) (m : Bool) (t : Bool) :
    ∀ L : List Entry,
      side (fees den h m L) t = (L.map fun e => if e.h = h then side (rates den m e) t else 0).sum
  | [] => side_zero t
  | e :: es => by
    have ih := fees_side den h m t es
    by_cases he : e.h = h
    · simp only [fees, if_pos he.symm, List.map_cons, List.sum_cons, if_pos he, side_plus, ih]
    · simp only [fees, if_neg (Ne.symm he), List.map_cons, List.sum_cons, if_neg he, zero_add, ih]

theorem fees_side_nonneg (den h : ℕ) (m : Bool) (t : Bool) (L : List Entry) :
    0 ≤ side (fees den h m L) t := by
  rw [fees_side]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact side_rates_nonneg den m e t
  · exact le_rfl

theorem fees_append (den h : ℕ) (m : Bool) :
    ∀ A B : List Entry, fees den h m (A ++ B) = plus (fees den h m A) (fees den h m B)
  | [], B => by
    cases e : fees den h m B
    simp only [List.nil_append, fees, plus, zero_add]
    exact e
  | x :: A, B => by
    have ih := fees_append den h m A B
    by_cases hx : h = x.h
    · simp only [List.cons_append, fees, if_pos hx, ih]
      cases fees den h m A
      cases fees den h m B
      simp only [plus, add_assoc]
    · simp only [List.cons_append, fees, if_neg hx, ih]

theorem fees_tail (den h : ℕ) (m : Bool) :
    ∀ L : List Entry,
      (fees den h m L).tail = (L.map fun e => if e.h = h then (rates den m e).tail else 0).sum
  | [] => rfl
  | e :: es => by
    have ih := fees_tail den h m es
    by_cases he : e.h = h
    · simp only [fees, if_pos he.symm, List.map_cons, List.sum_cons, if_pos he, plus, ih]
    · simp only [fees, if_neg (Ne.symm he), List.map_cons, List.sum_cons, if_neg he, zero_add, ih]

theorem rates_tail_nonneg (den : ℕ) (m : Bool) (e : Entry) : 0 ≤ (rates den m e).tail := by
  cases m <;> simp only [rates, Bool.false_eq_true, if_false, if_true] <;> positivity

/-! ### Rows of `Core.core` -/

theorem foldlM_inv {α β : Type} (P : β → Prop) (f : List β → α → Option (List β)) :
    ∀ (l : List α) (init out : List β), (∀ x ∈ init, P x) →
      (∀ a ∈ l, ∀ o o', (∀ x ∈ o, P x) → f o a = some o' → ∀ x ∈ o', P x) →
      l.foldlM f init = some out → ∀ x ∈ out, P x
  | [], init, out, hi, _, h => by
    have e : init = out := Option.some.inj h
    subst e
    exact hi
  | a :: l, init, out, hi, hs, h => by
    rw [List.foldlM_cons] at h
    cases e : f init a with
    | none =>
      rw [e] at h
      exact absurd h (by simp)
    | some o =>
      rw [e] at h
      have h' : l.foldlM f o = some out := h
      exact foldlM_inv P f l o out (hs a List.mem_cons_self init o hi e)
        (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h'

theorem step_ok {P : CoreRow → Prop} (p : Prop) [Decidable p] (o1 o2 A B : List CoreRow)
    (h1 : ∀ x ∈ o1, P x) (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x)
    (st : (if p then some (o1 ++ A ++ B) else none) = some o2) : ∀ x ∈ o2, P x := by
  by_cases hp : p
  · rw [if_pos hp] at st
    have eq := Option.some.inj st
    subst eq
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · exact hA x hx
    · exact hB x hx
  · rw [if_neg hp] at st
    exact absurd st (by simp)

theorem core_rows (K : Uniform2752InteriorBandCore.Consts)
    (C : Uniform2752InteriorBandCore.CoreIn) :
    ∀ r ∈ (Uniform2752InteriorBandCore.core K C).getD [], r.1 < C.k := by
  intro r hr
  cases e : Uniform2752InteriorBandCore.core K C with
  | none =>
    rw [e] at hr
    simp at hr
  | some out =>
    rw [e, Option.getD_some] at hr
    unfold Uniform2752InteriorBandCore.core at e
    dsimp only at e
    refine foldlM_inv (fun r : CoreRow => r.1 < C.k) _ _ [] out (by simp) ?_ e r hr
    intro c hc o o' ho step
    beta_reduce at step
    refine foldlM_inv (fun r : CoreRow => r.1 < C.k) _ _ o o' ho ?_ step
    intro h _ o1 o2 ho1 st
    beta_reduce at st
    have hrow : ∀ (v tag : ℕ) (w : List ℕ),
        ∀ x ∈ (if v = 0 then [] else [((c, h, tag, w) : CoreRow)]), x.1 < C.k := by
      intro v tag w x hx
      split_ifs at hx
      · simp at hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact List.mem_range.mp hc
    exact step_ok _ o1 o2 _ _ ho1 (hrow _ 0 _) (hrow _ 1 _) st

/-! ### Core rows against gathered fees -/

/-- The core step numerator: matching rows at entering `c`, exit `h`, tag `m`. -/
def coreNum (K : Consts) (M : MatIn) (L : List CoreRow) (c h : ℕ) (m t : Bool) : ℕ :=
  ((L.filter fun r => (r.1 == c) && (r.2.1 == h) && (r.2.2.1 == m.toNat)).map fun r =>
    let ab := split K M r.1 r.2.1 r.2.2.2
    (if t then ab.2 else ab.1) * K.scale).sum

/-- The core entries of `Gather.parts` at entering count `n`. -/
def coreEnt (K : Consts) (M : MatIn) (L : List CoreRow) (n : ℕ) : List Entry :=
  ((L.flatMap (coreParts K M)).filter (fun p => p.1 == n)).map Prod.snd

theorem filter_map_sum_cons {α : Type} (p : α → Bool) (f : α → ℕ) (r : α) (L : List α) :
    (((r :: L).filter p).map f).sum = (if p r = true then f r else 0) + ((L.filter p).map f).sum := by
  by_cases h : p r = true <;> simp [List.filter_cons, h]

theorem row_le (K : Consts) (M : MatIn) (den c_in j : ℕ) (m t : Bool) (S : Finset ℕ)
    (hS : ∀ n ∈ S, min n M.l = j) (c h tag : ℕ) (raw : List ℕ) :
    ∑ n ∈ S, (((if ((c == c_in) && (h == n) && (tag == m.toNat)) = true then
        (if t then (split K M c h raw).2 else (split K M c h raw).1) * K.scale else 0 : ℕ) : ℚ) /
        den * (K.ratio : ℚ) ^ (n - M.l)) ≤
      ((((coreParts K M (c, h, tag, raw)).filter (fun p => p.1 == c_in)).map Prod.snd).map
        fun e => if e.h = j then side (rates den m e) t else 0).sum := by
  have rnn : 0 ≤ ((((coreParts K M (c, h, tag, raw)).filter (fun p => p.1 == c_in)).map
      Prod.snd).map fun e => if e.h = j then side (rates den m e) t else 0).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    split
    · exact side_rates_nonneg den m e t
    · exact le_rfl
  by_cases hit : c = c_in ∧ tag = m.toNat ∧ h ∈ S
  · obtain ⟨rfl, rfl, hh⟩ := hit
    rw [Finset.sum_eq_single h ?_ (fun hn => absurd hh hn)]
    · simp only [beq_self_eq_true, Bool.and_self, if_true]
      set ab := split K M c h raw with hab
      by_cases z : ab.1 = 0 ∧ ab.2 = 0
      · have v0 : (if t then ab.2 else ab.1) = 0 := by
          cases t <;> simp [z.1, z.2]
        rw [v0, zero_mul, Nat.cast_zero, zero_div, zero_mul]
        exact rnn
      · have hj : min h M.l = j := hS h hh
        simp only [coreParts, ← hab, if_neg z, List.filter_cons, beq_self_eq_true, if_true,
          List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [if_pos (show (add6 (unit6 (min h M.l) (m.toNat * 3)
            (ab.1 * (K.ratio ^ (h - M.l) * K.scale)))
            (unit6 (min h M.l) (m.toNat * 3 + 1) (ab.2 * (K.ratio ^ (h - M.l) * K.scale)))).h = j
            from hj)]
        cases m <;> cases t <;> simp [side, rates, add6, unit6] <;>
          (try (apply le_of_eq; push_cast; ring))
    · intro n _ hn
      have : ((c == c) && (h == n) && (m.toNat == m.toNat)) = false := by
        simp [Ne.symm hn]
      rw [if_neg (by rw [this]; decide), Nat.cast_zero, zero_div, zero_mul]
  · have zero : ∀ n ∈ S, (((if ((c == c_in) && (h == n) && (tag == m.toNat)) = true then
        (if t then (split K M c h raw).2 else (split K M c h raw).1) * K.scale else 0 : ℕ) : ℚ) /
        den * (K.ratio : ℚ) ^ (n - M.l)) = 0 := by
      intro n hn
      rw [if_neg, Nat.cast_zero, zero_div, zero_mul]
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨⟨e1, e2⟩, e3⟩
      exact hit ⟨e1, e3, e2 ▸ hn⟩
    rw [Finset.sum_eq_zero zero]
    exact rnn

theorem core_le (K : Consts) (M : MatIn) (den c_in j : ℕ) (m t : Bool) (S : Finset ℕ)
    (hS : ∀ n ∈ S, min n M.l = j) :
    ∀ L : List CoreRow,
      ∑ n ∈ S, ((coreNum K M L c_in n m t : ℕ) : ℚ) / den * (K.ratio : ℚ) ^ (n - M.l) ≤
        side (fees den j m (coreEnt K M L c_in)) t
  | [] => by
    simp [coreNum, coreEnt, fees, side_zero]
  | r :: L => by
    have ih := core_le K M den c_in j m t S hS L
    rw [fees_side] at ih ⊢
    obtain ⟨c, h, tag, raw⟩ := r
    have row := row_le K M den c_in j m t S hS c h tag raw
    have split_l : ∀ n, ((coreNum K M ((c, h, tag, raw) :: L) c_in n m t : ℕ) : ℚ) / den *
        (K.ratio : ℚ) ^ (n - M.l) =
        (((if ((c == c_in) && (h == n) && (tag == m.toNat)) = true then
          (if t then (split K M c h raw).2 else (split K M c h raw).1) * K.scale else 0 : ℕ) : ℚ) /
          den * (K.ratio : ℚ) ^ (n - M.l)) +
        ((coreNum K M L c_in n m t : ℕ) : ℚ) / den * (K.ratio : ℚ) ^ (n - M.l) := by
      intro n
      unfold coreNum
      rw [filter_map_sum_cons, Nat.cast_add, add_div, add_mul]
    simp only [split_l, Finset.sum_add_distrib]
    have right : coreEnt K M ((c, h, tag, raw) :: L) c_in =
        ((coreParts K M (c, h, tag, raw)).filter (fun p => p.1 == c_in)).map Prod.snd ++
          coreEnt K M L c_in := by
      simp only [coreEnt, List.flatMap_cons, List.filter_append, List.map_append]
    rw [right, List.map_append, List.sum_append]
    exact add_le_add row ih

/-! ### List sums as finite sums -/

theorem sum_map_range (f : ℕ → ℚ) : ∀ N : ℕ, ((List.range N).map f).sum = ∑ i ∈ range N, f i
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f N,
      Finset.sum_range_succ]
    simp

theorem sum_flatMap {α β : Type} (f : α → List β) (g : β → ℚ) :
    ∀ L : List α, ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap f g L,
      List.map_cons, List.sum_cons]

theorem sum_filterMap {α β : Type} (g : α → Option β) (G : β → ℚ) :
    ∀ L : List α, ((L.filterMap g).map G).sum = (L.map fun a => (g a).elim 0 G).sum
  | [] => rfl
  | a :: L => by
    have ih := sum_filterMap g G L
    cases e : g a with
    | none => simp [List.filterMap_cons, e, ih]
    | some r => simp [List.filterMap_cons, e, ih]

theorem sum_zipIdx_take (φ : ℕ → ℕ → ℚ) (zero : ∀ i, φ 0 i = 0) :
    ∀ (v : List ℕ) (N k : ℕ),
      (((v.take N).zipIdx k).map fun p => φ p.1 p.2).sum =
        ∑ i ∈ range N, φ (v.getD i 0) (k + i)
  | [], N, k => by
    simp only [List.take_nil, List.zipIdx_nil, List.map_nil, List.sum_nil, List.getD_nil, zero,
      sum_const_zero]
  | _ :: _, 0, k => by simp
  | a :: t, N + 1, k => by
    have ih := sum_zipIdx_take φ zero t N (k + 1)
    rw [List.take_succ_cons, List.zipIdx_cons, List.map_cons, List.sum_cons, ih,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

/-! ### Fibre sums -/

theorem fiber_le {X : Type} (A : Finset X) (key : X → ℕ) (G : X → ℚ) (F : ℕ → ℚ)
    (S : Finset ℕ) (nn : ∀ x ∈ A, 0 ≤ G x) (Fnn : ∀ n ∈ S, 0 ≤ F n)
    (pin : ∀ x ∈ A, ∀ y ∈ A, key x = key y → G x ≠ 0 → G y ≠ 0 → x = y)
    (bound : ∀ x ∈ A, G x ≠ 0 → G x ≤ F (key x))
    (hS : ∀ x ∈ A, G x ≠ 0 → key x ∈ S) :
    ∑ x ∈ A, G x ≤ ∑ n ∈ S, F n := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  set A' := A.filter fun x => G x ≠ 0 with hA'
  have mem : ∀ x ∈ A', x ∈ A ∧ G x ≠ 0 := fun x hx => Finset.mem_filter.mp hx
  calc ∑ x ∈ A', G x ≤ ∑ x ∈ A', F (key x) :=
        Finset.sum_le_sum fun x hx => bound x (mem x hx).1 (mem x hx).2
    _ = ∑ n ∈ A'.image key, F n := by
        rw [Finset.sum_image]
        intro x hx y hy e
        exact pin x (mem x hx).1 y (mem y hy).1 e (mem x hx).2 (mem y hy).2
    _ ≤ ∑ n ∈ S, F n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => Fnn n hn
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        exact hS x (mem x hx).1 (mem x hx).2

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.CoreRowLists

#print axioms Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.CoreRowLists.core_rows
#print axioms Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.CoreRowLists.core_le
#print axioms Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.CoreRowLists.fiber_le
