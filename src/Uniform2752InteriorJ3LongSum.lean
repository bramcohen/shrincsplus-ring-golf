import Uniform2752InteriorJ3KeyOut
import Uniform2752InteriorJ3GapTab

/-! The long sum of InteriorLongSum2752 for one sampled rate: `mainH_le`,
`mainH q r caps h col ≤ 2^150 · Σ_k digit(Wd k, col, h, idx)` over the keys of a
load, from one `keyAll` check per key. A key outside the load (`m > q`, or one of
the six with an empty gap list) contributes zero. Digits are added as `Nat`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSieveBinsTab Uniform2752InteriorBandSieveBinsLookup
open Uniform2752InteriorJ3GapTab
set_option autoImplicit false

theorem le_mul_ceildiv (a d : Nat) (hd : 0 < d) : a ≤ d * ceildiv a d := by
  unfold ceildiv
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  generalize d * ((a + d - 1) / d) = P at *
  omega

theorem ceildiv_mul (d k : Nat) (hd : 0 < d) : ceildiv (d * k) d = k := by
  unfold ceildiv
  have e : d * k + d - 1 = (d - 1) + k * d := by rw [Nat.mul_comm k d]; omega
  rw [e, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem ceildiv_add (a b d : Nat) (hd : 0 < d) : ceildiv (a + b) d ≤ ceildiv a d + ceildiv b d := by
  have h1 := le_mul_ceildiv a d hd
  have h2 := le_mul_ceildiv b d hd
  have h : a + b ≤ d * (ceildiv a d + ceildiv b d) := by rw [Nat.mul_add]; omega
  have := ceildiv_mono d h
  rwa [ceildiv_mul d _ hd] at this

theorem ceildiv_sum {α : Type} (f : α → Nat) (d : Nat) (hd : 0 < d) :
    ∀ l : List α, ceildiv (l.map f).sum d ≤ (l.map fun x => ceildiv (f x) d).sum := by
  intro l
  induction l with
  | nil =>
    show ceildiv 0 d ≤ 0
    unfold ceildiv
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (ceildiv_add _ _ d hd) (Nat.add_le_add_left ih _)

/-- A ceiling at `D` is at most `U` times the ceiling at `D · U`. -/
theorem ceildiv_scale (a D U : Nat) (hD : 0 < D) (hU : 0 < U) : ceildiv a D ≤ U * ceildiv a (D * U) := by
  have h := le_mul_ceildiv a (D * U) (Nat.mul_pos hD hU)
  rw [Nat.mul_assoc] at h
  have := ceildiv_mono D h
  rwa [ceildiv_mul D _ hD] at this

/-- The six keys below `34 × 3` with an empty gap list. -/
def emptyKeys : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (32, 2), (33, 1), (33, 2)]

/-- The keys of load `q`, in the generator's order. -/
def keysQ (q : Nat) : List (Nat × Nat) := keysL.filter fun k => decide (k.1 ≤ q) && !(emptyKeys.contains k)

theorem mem_keysL {k : Nat × Nat} (h : k ∈ keysL) : k.1 < 34 ∧ k.2 < 3 := by
  simp only [keysL, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

theorem mem_keysQ {q : Nat} {k : Nat × Nat} (h : k ∈ keysQ q) : k.1 < 34 ∧ k.2 < 3 :=
  mem_keysL (List.mem_of_mem_filter h)

theorem empty_gaps : ∀ k ∈ emptyKeys, gapList k.1 k.2 = [] := by
  intro k hk
  simp only [emptyKeys, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [← glOf_eq _ _ (by decide) (by decide)]; decide)

theorem summand_out (q r : Nat) (caps : List Nat) (i j col : Nat) (k : Nat × Nat)
    (hk : (decide (k.1 ≤ q) && !(emptyKeys.contains k)) = false) : summand q r caps i j col k.1 k.2 = 0 := by
  have hP : profilesFor q r caps k.1 k.2 = [] := by
    unfold profilesFor
    by_cases hq : q < k.1
    · rw [if_pos hq]
    · rw [if_neg hq]
      have hc : emptyKeys.contains k = true := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hk
        rcases hk with hk | hk
        · omega
        · exact hk
      rw [empty_gaps k (by simpa using hc)]
      rfl
  unfold summand
  dsimp only
  rw [hP]
  rfl

theorem sum_filter {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false → f x = 0) → (l.map f).sum = ((l.filter p).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [List.filter_cons]
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hp : p x
    · simp only [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..) hp, Nat.zero_add, ih']
      rfl
    · simp only [List.map_cons, List.sum_cons, ih', if_true]

theorem partialRef_keys (q r : Nat) (caps : List Nat) (i j col : Nat) :
    partialRef q r caps i j col = ((keysQ q).map fun k => summand q r caps i j col k.1 k.2).sum := by
  rw [partialRef_eq, keysQ]
  exact sum_filter _ _ keysL fun k _ hk => summand_out q r caps i j col k hk

theorem sum_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_comm {α β : Type} (F : α → β → Nat) (l1 : List α) (l2 : List β) :
    (l1.map fun a => (l2.map fun b => F a b).sum).sum = (l2.map fun b => (l1.map fun a => F a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_add]

/-- The long sum of one sampled rate `R[idx]`. -/
theorem mainH_le (q : Nat) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61) (caps : List Nat)
    (Wd : Nat → Nat → List (List Nat))
    (hok : ∀ k ∈ keysQ q, keyAll 2000 232 menu R q (caps.getD 0 0) k.1 k.2 (glOf k.1 k.2)
      (fun i => keyRows (binsD i) k.1 k.2) (Wd k.1 k.2) = true)
    (col : Nat) (hcol : col < 21) (h : Nat) (hh : h < CUT + 1) (idx : Nat) (hidx : idx < R.length) :
    mainH q (R.getD idx 0) caps h col ≤ UC * ((keysQ q).map fun k => digit (Wd k.1 k.2) col h idx).sum := by
  let G : Nat → Nat × Nat → Nat := fun i k =>
    if min i CUT ≤ h then ceildiv (summand q (R.getD idx 0) caps i (h - min i CUT) col k.1 k.2) (DI i * UC) else 0
  have step : mainH q (R.getD idx 0) caps h col ≤
      ((iRange q).map fun i => UC * ((keysQ q).map fun k => G i k).sum).sum := by
    unfold mainH
    apply sum_map_le
    intro i _
    rw [← sum_mul_left]
    by_cases hc : min i CUT ≤ h
    · rw [if_pos hc, partialRef_keys]
      have hD : 0 < FAR * NEAR * T ^ i := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      refine le_trans (ceildiv_sum _ _ hD _) (sum_map_le _ _ _ fun k _ => ?_)
      show _ ≤ UC * (if min i CUT ≤ h then _ else 0)
      rw [if_pos hc]
      have e : FAR * NEAR * T ^ i = DI i := rfl
      rw [e]
      exact ceildiv_scale _ _ _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)
    · rw [if_neg hc]
      exact Nat.zero_le _
  refine le_trans step ?_
  rw [sum_mul_left, sum_comm]
  apply Nat.mul_le_mul_left
  apply sum_map_le
  intro k hk
  obtain ⟨hm, he⟩ := mem_keysQ hk
  exact keyAll_spec 2000 232 (by decide) (by decide) menu R hR q caps k.1 k.2 hm he (glOf k.1 k.2)
    (glOf_eq _ _ hm he) (Wd k.1 k.2) (hok k hk) col hcol h hh idx hidx

/-- The decoded long total `L` of InteriorLongSum2752 at `(h, f, z)` and rate index
`idx`: the digits of the columns `7a + z` with `f ≤ a ≤ 2`, over the keys. -/
def Lsum (keys : List (Nat × Nat)) (Wd : Nat → Nat → List (List Nat)) (idx h f z : Nat) : Nat :=
  ((List.range 3).map fun a => if f ≤ a then (keys.map fun k => digit (Wd k.1 k.2) (7 * a + z) h idx).sum else 0).sum

/-- The first inequality of InteriorLongSum2752 over the columns of `(f, z)`. -/
theorem mainH_cols_le (q : Nat) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61) (caps : List Nat)
    (Wd : Nat → Nat → List (List Nat))
    (hok : ∀ k ∈ keysQ q, keyAll 2000 232 menu R q (caps.getD 0 0) k.1 k.2 (glOf k.1 k.2)
      (fun i => keyRows (binsD i) k.1 k.2) (Wd k.1 k.2) = true)
    (h : Nat) (hh : h < CUT + 1) (idx : Nat) (hidx : idx < R.length) (f z : Nat) (hz : z < 7) :
    ((List.range 3).map fun a => if f ≤ a then mainH q (R.getD idx 0) caps h (7 * a + z) else 0).sum ≤
      UC * Lsum (keysQ q) Wd idx h f z := by
  unfold Lsum
  rw [← sum_mul_left]
  apply sum_map_le
  intro a ha
  have ha3 := List.mem_range.mp ha
  by_cases hf : f ≤ a
  · rw [if_pos hf, if_pos hf]
    exact mainH_le q menu R hR caps Wd hok (7 * a + z) (by omega) h hh idx hidx
  · rw [if_neg hf, if_neg hf]
    exact Nat.zero_le _

end Uniform2752InteriorJ3
