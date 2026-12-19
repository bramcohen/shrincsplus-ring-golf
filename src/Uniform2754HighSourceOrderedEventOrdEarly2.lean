import Uniform2754HighSourceOrderedEventOrdRec2
import Uniform2754HighSourceOrderedEventOrdEarly
/-!
No ordinary pins before date 10 for the restricted charge (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.
Imports `OrdRec2` (danieljperry-c1, 1fdb50cd) and `OrdEarly`.

The labels of `Srec2` / `Rcrec2` can only be consumed by descendants: a pin `(s, y)` carried by a node `(t, x)` that is not a descendant
(`DescOf t x (s, y)`) gives `0` (`Srec2_zero_of_bad`), and a pin that is not a descendant of the kid of a root at a date `>= t` gives
`Rcrec2 .. t B = 0` (`Rcrec2_zero_of_bad`).  The descendants of roots at a date `<= 9` are `Near path` (`OrdEarly`), and `x`, `sh x` cannot both be
`Near` there; every pin of a paired family has its partner pinned at the same date.  Hence
* `Rcrec2_zero_of_early_pin` : `Rcrec2 .. (pinsOf 0 Q) N N 0 (pinsOf 0 Q) = 0` when `Q` is paired and `Q i` is nonempty for some `i <= 9`;
* `wo2_eq_early` : `wo2` equals the same sum restricted to the paired `Q` with `Q i = empty` for all `i <= 9`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false

/-- `p` is carried by the node `(t, x)` along kid steps: `p` is the node itself or a descendant of a kid. -/
inductive DescOf : ℕ → Site → Pin → Prop
  | refl (t : ℕ) (x : Site) : DescOf t x (t, x)
  | step (t : ℕ) (x c : Site) (p : Pin) (hc : c ∈ kids {x}) (h : DescOf (t + 1) c p) : DescOf t x p

theorem desc_date_le {t : ℕ} {x : Site} {p : Pin} (h : DescOf t x p) : t ≤ p.1 := by
  induction h with
  | refl t x => exact le_refl _
  | step t x c p hc h ih => omega

/-- The pin `p` is a descendant of a kid of a root at some date `j >= t`. -/
def RootReach (roots : ℕ → Finset Site) (t : ℕ) (p : Pin) : Prop :=
  ∃ j, t ≤ j ∧ ∃ x ∈ roots j, ∃ c ∈ kids {x}, DescOf (j + 1) c p

theorem RootReach_mono {roots : ℕ → Finset Site} {t : ℕ} {p : Pin} (h : RootReach roots (t + 1) p) :
    RootReach roots t p := by
  obtain ⟨j, hj, hr⟩ := h
  exact ⟨j, by omega, hr⟩

/-! ### Labels that cannot be consumed give zero -/

theorem kidFac2_zero_of_child {q : ℚ} {r F : ℕ → ℚ} (R : Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) (g : Site → Finset Pin) {c : Site}
    (hc : c ∈ kids {x}) {p : Pin} (hpc : p ∈ g c) (hbad : ¬ DescOf (t + 1) c p)
    (hS : ∀ A t x, (∃ p ∈ A, ¬ DescOf t x p) → S A t x = 0) :
    kidFac2 q r F R P S t x g = 0 := by
  unfold kidFac2
  refine Finset.prod_eq_zero hc ?_
  have hne : g c ≠ ∅ := Finset.ne_empty_of_mem hpc
  rw [if_neg hne]
  by_cases hz : (t + 1, c) ∈ g c ∧ ¬ canonLeg R P t x c
  · rw [if_pos hz]
  · rw [if_neg hz, hS (g c) (t + 1) c ⟨p, hpc, hbad⟩, mul_zero]

theorem sum_splits_zero_of_bad {q : ℚ} {r F : ℕ → ℚ} (R : Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) (A : Finset Pin) {p : Pin} (hp : p ∈ A)
    (hbad : ¬ DescOf t x p)
    (hS : ∀ A t x, (∃ p ∈ A, ¬ DescOf t x p) → S A t x = 0) :
    ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
      kidFac2 q r F R P S t x g = 0 := by
  refine Finset.sum_eq_zero fun g hg => ?_
  have hs : Splits x A g := by rw [Finset.mem_filter] at hg; exact hg.2
  have hp' : p ∈ (kids {x}).biUnion g := (congrArg (p ∈ ·) hs.2.2).mpr hp
  obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp'
  exact kidFac2_zero_of_child R P S t x g hc hpc (fun h => hbad (DescOf.step t x c p hc h)) hS

theorem Srec2_zero_of_bad {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) :
    ∀ (m t : ℕ) (x : Site) (A : Finset Pin), (∃ p ∈ A, ¬ DescOf t x p) →
      Srec2 q r F roots a b P m A t x = 0 := by
  intro m
  induction m with
  | zero =>
    intro t x A hA
    obtain ⟨p, hp, _⟩ := hA
    have hne : A ≠ ∅ := Finset.ne_empty_of_mem hp
    simp only [Srec2]
    rw [if_neg hne]
  | succ m ih =>
    intro t x A hA
    obtain ⟨p, hp, hbad⟩ := hA
    have hne : A ≠ ∅ := Finset.ne_empty_of_mem hp
    have hS : ∀ A' t' x', (∃ p ∈ A', ¬ DescOf t' x' p) → Srec2 q r F roots a b P m A' t' x' = 0 :=
      fun A' t' x' h => ih t' x' A' h
    simp only [Srec2]
    by_cases hr : x ∈ roots t
    · rw [if_pos hr, if_neg hne]
    · rw [if_neg hr]
      by_cases hA' : (t, x) ∈ A
      · rw [if_pos hA']
        have hpe : p ∈ A.erase (t, x) :=
          Finset.mem_erase.mpr ⟨fun h => hbad (by rw [h]; exact DescOf.refl t x), hp⟩
        rw [sum_splits_zero_of_bad (q := q) (r := r) (F := F) (roots t) P _ t x _ hpe
          (fun h => hbad h) hS, mul_zero]
      · rw [if_neg hA']
        by_cases hP : (t, x) ∈ P
        · rw [if_pos hP]
        · rw [if_neg hP]
          by_cases hpa : rootPartner (roots t) x
          · rw [if_pos hpa, sum_splits_zero_of_bad (q := q) (r := r) (F := F) (roots t) P _ t x A hp
              hbad hS, mul_zero]
          · rw [if_neg hpa, if_neg hne, sum_splits_zero_of_bad (q := q) (r := r) (F := F) (roots t) P
              _ t x A hp hbad hS]

theorem Rcrec2_zero_of_bad {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) (N : ℕ) :
    ∀ (n t : ℕ) (B : Finset Pin), (∃ p ∈ B, ¬ RootReach roots t p) →
      Rcrec2 q r F roots a b P N n t B = 0 := by
  intro n
  induction n with
  | zero =>
    intro t B hB
    obtain ⟨p, hp, _⟩ := hB
    have hne : B ≠ ∅ := Finset.ne_empty_of_mem hp
    simp only [Rcrec2]
    rw [if_neg hne]
  | succ n ih =>
    intro t B hB
    obtain ⟨p, hp, hbad⟩ := hB
    have hS : ∀ A t' x', (∃ p ∈ A, ¬ DescOf t' x' p) →
        Sfix2 q r F roots a b P N A t' x' = 0 :=
      fun A t' x' h => Srec2_zero_of_bad roots a b P (N - t') t' x' A h
    simp only [Rcrec2]
    refine Finset.sum_eq_zero fun B0 hB0 => Finset.sum_eq_zero fun g hg => ?_
    have hsp : SplitsR (roots t) B0 g := by rw [Finset.mem_filter] at hg; exact hg.2
    by_cases hpB0 : p ∈ B0
    · have hp' : p ∈ (kids (roots t)).biUnion g := (congrArg (p ∈ ·) hsp.2.2).mpr hpB0
      obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp'
      obtain ⟨x, hx, bb, hxb⟩ := (mem_kids _ _).1 hc
      have hcx : c ∈ kids {x} := (mem_kids _ _).2 ⟨x, Finset.mem_singleton_self x, bb, hxb⟩
      have hz : kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g = 0 := by
        refine kidFac2_zero_of_child (roots t) P _ t x g hcx hpc (fun h => hbad ?_) hS
        exact ⟨t, le_refl t, x, hx, c, hcx, h⟩
      rw [Finset.prod_eq_zero hx hz, zero_mul]
    · have hp2 : p ∈ B \ B0 := Finset.mem_sdiff.mpr ⟨hp, hpB0⟩
      have h0 : Rcrec2 q r F roots a b P N n (t + 1) (B \ B0) = 0 :=
        ih (t + 1) (B \ B0) ⟨p, hp2, fun h => hbad (RootReach_mono h)⟩
      rw [h0, mul_zero]

/-! ### Reach of the roots stays `Near` before date 10 -/

section Early
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
include hp hr0 hrs

theorem near_of_desc {t : ℕ} {x : Site} {p : Pin} (hd : DescOf t x p) :
    Near path t {x} → p.1 ≤ 9 → Near path p.1 {p.2} := by
  induction hd with
  | refl t x => intro h _; exact h
  | step t x c p hc hd ih =>
    intro hN h9
    have hle := desc_date_le hd
    refine ih ?_ h9
    have hk : Near path (t + 1) (kids {x}) := near_kid path bit hp (by omega) hN
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact hk y hc

theorem near_of_rootReach {p : Pin} (h9 : p.1 ≤ 9) (h : RootReach roots 0 p) :
    Near path p.1 {p.2} := by
  obtain ⟨j, -, x, hx, c, hc, hd⟩ := h
  have hle := desc_date_le hd
  have hY : Near path j {x} := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact near_roots path bit hp roots hr0 hrs j y hx
  have hk : Near path (j + 1) (kids {x}) := near_kid path bit hp (by omega) hY
  refine near_of_desc path bit hp roots hr0 hrs hd ?_ h9
  intro y hy
  rw [Finset.mem_singleton] at hy
  subst hy
  exact hk y hc

end Early

theorem no_two_near {path : ℕ → Site} {t : ℕ} (ht : t ≤ 9) {z : Site} (h1 : Near path t {z})
    (h2 : Near path t {sh z}) : False := by
  have hT : Near path t ({z, sh z} : Finset Site) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst h; exact h1 y (Finset.mem_singleton_self y)
    · rw [Finset.mem_singleton] at h
      subst h
      exact h2 _ (Finset.mem_singleton_self _)
  have hE := ordNodes_empty_of_near path ht (R := ∅) hT
  have hz : z ∈ ordNodes (∅ : Finset Site) ({z, sh z} : Finset Site) :=
    mem_ordNodes.2 ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _,
      Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.notMem_empty _⟩⟩
  rw [hE] at hz
  exact Finset.notMem_empty _ hz

section Final
variable {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (hr0 : roots 0 = ∅) (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
include hp hr0 hrs

theorem Rcrec2_zero_of_early_pin (N : ℕ) (Q : Fin (N + 1) → Finset Site)
    (hQ : PairedQ roots 0 Q) (i : Fin (N + 1)) (hi : i.val ≤ 9) (hne : Q i ≠ ∅) :
    Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q) = 0 := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hpair := (hQ i x hx).2
  obtain ⟨z, hz, hsz⟩ : ∃ z, z ∈ Q i ∧ sh z ∈ Q i := by
    rcases hpair with h | ⟨y, hy, hyx⟩
    · exact ⟨x, hx, h⟩
    · exact ⟨y, hy, by rw [hyx]; exact hx⟩
  have hmem : ∀ w ∈ Q i, (0 + i.val, w) ∈ pinsOf 0 Q := by
    intro w hw
    unfold pinsOf
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  refine Rcrec2_zero_of_bad roots a b _ N N 0 _ ?_
  by_cases h1 : RootReach roots 0 (0 + i.val, z)
  · refine ⟨(0 + i.val, sh z), hmem _ hsz, fun h2 => ?_⟩
    have n1 := near_of_rootReach path bit hp roots hr0 hrs (p := (0 + i.val, z)) (by simp; omega) h1
    have n2 := near_of_rootReach path bit hp roots hr0 hrs (p := (0 + i.val, sh z))
      (by simp; omega) h2
    simp only [Nat.zero_add] at n1 n2
    exact no_two_near hi n1 n2
  · exact ⟨_, hmem z hz, h1⟩

theorem wo2_eq_early (N : ℕ) :
    wo2 q r F roots a b N =
      ∑ Q ∈ ((((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
          (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter
          (fun Q => ∀ i : Fin (N + 1), i.val ≤ 9 → Q i = ∅)),
        Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q) := by
  unfold wo2
  symm
  refine Finset.sum_filter_of_ne fun Q hQ hne => ?_
  intro i hi
  by_contra hQi
  exact hne (Rcrec2_zero_of_early_pin roots path bit hp hr0 hrs N Q (Finset.mem_filter.mp hQ).2.2 i hi hQi)

end Final

#print axioms Rcrec2_zero_of_early_pin
#print axioms wo2_eq_early
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
