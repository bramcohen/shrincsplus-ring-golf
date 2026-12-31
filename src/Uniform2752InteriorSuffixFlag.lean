import Uniform2752InteriorSuffix

/-! Entrywise rounding through one flag, including the first-date mixture.
See InteriorSuffixRound2752 and ReaderSuffixFlag2752. -/
namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue
set_option autoImplicit false

private theorem samePairs {α : Type} (xs : List α) : List.Forall₂ Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

private theorem pairedMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {xs : List α} {ys : List β} {f : α → γ} {g : β → δ}
    (h : List.Forall₂ R xs ys) (step : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (step _ _ h) ih

private theorem pairedFold {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    {f : ℚ × ℚ → α → ℚ × ℚ} {g : ℕ × ℕ → β → ℕ × ℕ}
    {p : ℚ × ℚ} {v : ℕ × ℕ} (h : List.Forall₂ R xs ys) (base : PairLE p v)
    (step : ∀ a b, R a b → ∀ u w, PairLE u w → PairLE (f u a) (g w b)) :
    PairLE (xs.foldl f p) (ys.foldl g v) := by
  induction h generalizing p v with
  | nil => exact base
  | cons h _ ih => exact ih (step _ _ h _ _ base)

private theorem advRow_le {l r : QVec} {L R : Vec} (hl : VecLE l L) (hr : VecLE r R)
    (row : List Entry) : PairLE (qadvRow l r row) (advRow L R row) := by
  unfold qadvRow advRow
  refine pairedFold (samePairs row) (by simp [PairLE]) ?_
  intro e e' he u w acc
  subst e'
  have a := vec_at hl e.h
  have b := vec_at hr e.h
  have wt : ∀ (n : ℕ) {x y : ℚ}, x ≤ y → (n : ℚ) * x ≤ n * y :=
    fun n {x y} h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have extra := add_le_add (add_le_add (wt e.x a.1) (wt e.y b.1))
    (wt e.z (max_le_max a.1 b.1))
  simp only [PairLE, Nat.cast_add, Nat.cast_mul, Nat.cast_max]
  exact ⟨add_le_add (add_le_add (add_le_add (add_le_add acc.1 (wt e.a a.1))
      (wt e.b b.1)) (wt e.t (max_le_max a.1 b.1))) extra,
    add_le_add (add_le_add (add_le_add (add_le_add acc.2 (wt e.a a.2))
      (wt e.b b.2)) (wt e.t (max_le_max a.2 b.2))) extra⟩

theorem adv_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (op : Op) (f : ℕ) :
    VecLE (qadvance op V f) (advance op W f) := by
  have l := read_le h (2 * f % 8) (show VecLE [] [] from .nil)
  have r := read_le h ((2 * f + 1) % 8) l
  unfold qadvance advance
  refine pairedMap (samePairs op) ?_
  intro row row' e
  subst row'
  exact advRow_le l r row

private theorem div_cdiv_le {x : ℚ} {n : ℕ} (h : x ≤ n) (d : ℕ) :
    x / d ≤ (cdiv n d : ℚ) := by
  by_cases hd : d = 0
  · simp [hd, cdiv]
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  have hn : n ≤ d * cdiv n d := by
    unfold cdiv
    have eq := Nat.div_add_mod (n + d - 1) d
    have lt := Nat.mod_lt (n + d - 1) pos
    omega
  apply (div_le_iff₀ (by positivity : 0 < (d : ℚ))).mpr
  rw [mul_comm]
  exact h.trans (by exact_mod_cast hn)

theorem scale_le {v : QVec} {w : Vec} (h : VecLE v w) (d : ℕ) :
    VecLE (qscale d v) (rounded d w) := by
  unfold qscale rounded
  refine pairedMap h ?_
  intro x y xy
  exact ⟨div_cdiv_le xy.1 d, div_cdiv_le xy.2 d⟩

theorem mix_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (c : ℕ) (m : List ℕ) :
    PairLE (qmixRow V c m) (mixRow W c m) := by
  unfold qmixRow mixRow
  refine pairedFold h (by simp [PairLE]) ?_
  intro x y xy u w acc
  have p := vec_at xy.2 c
  have wt := Nat.cast_nonneg (α := ℚ) (m.getD y.1 0)
  simp only [PairLE, Nat.cast_add, Nat.cast_mul, xy.1]
  exact ⟨add_le_add acc.1 (mul_le_mul_of_nonneg_right p.1 wt),
    add_le_add acc.2 (mul_le_mul_of_nonneg_right p.2 wt)⟩

private theorem appendFlags {V X : QFlags} {W Y : Flags}
    (h : FlagsLE V W) (k : FlagsLE X Y) : FlagsLE (V ++ X) (W ++ Y) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem flag_le {V : QFlags} {W : Flags} {Z : QChanges} {T : Changes}
    (h : FlagsLE V W) (k : ChangesLE Z T) (d f : ℕ) (first : Bool) (fi : FlagIn) :
    let p := qflagStep d f V Z first fi
    let t := flagStep d f W T first fi
    VecLE p.1 t.1 ∧ FlagsLE p.2 t.2 := by
  have plain := adv_le h fi.plain fi.f
  have extra : FlagsLE
      (Z.map (fun z => (z.1, qadvance fi.plain z.2 fi.f)) ++
        fi.locals.map (fun a => (a.1, qadvance a.2 V fi.f)))
      (T.map (fun z => (z.1, advance fi.plain z.2 fi.f)) ++
        fi.locals.map (fun a => (a.1, advance a.2 W fi.f))) := by
    refine appendFlags (pairedMap k ?_) (pairedMap (samePairs fi.locals) ?_)
    · intro x y xy
      exact ⟨xy.1, adv_le xy.2 fi.plain fi.f⟩
    · intro x y e
      subst y
      exact ⟨rfl, adv_le h x.2 fi.f⟩
  cases first with
  | false =>
    simp only [qflagStep, flagStep, Bool.false_eq_true, if_false]
    refine ⟨scale_le plain d, pairedMap extra ?_⟩
    intro x y xy
    exact ⟨xy.1, scale_le xy.2 d⟩
  | true =>
    simp only [qflagStep, flagStep, if_true]
    refine ⟨scale_le (pairedMap (samePairs fi.mix.zipIdx) ?_) (d * f), .nil⟩
    intro x y e
    subst y
    exact mix_le (.cons ⟨rfl, plain⟩ extra) x.2 x.1

#print axioms adv_le
#print axioms scale_le
#print axioms mix_le
#print axioms flag_le
end Uniform2752InteriorBandTargets
