import Uniform2754HighSourceOrderedEventOrdAntiRuns
/-!
Orphans and free runs of Dan's Step 2 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`OrphanAt Q roots s q` : the pin `q` (at date `s + 1`) is an ORPHAN, i.e. no parent of `q` is a root of date `s` or a pin of `Q s`.
`FreeRunAt Q roots s x l` : the run `avIvl x l ∪ avIvl (sh x) l` is contained in the pins `Q (s+1)` and none of its sites is an orphan.
`free_run_sub_kids` : a free run lies in `kids (roots s ∪ Q s)`.
`free_run_parents_two_runs` : for `1 <= l`, a free run has a site `x` and its antipode `sh x` each with a parent in `roots s ∪ Q s`, and these two
parents are NEVER in one common run `avIvl y m ∪ avIvl (sh y) m` with `m <= 511` (OrdAntiRuns): they are in two different runs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def OrphanAt (Q roots : ℕ → Finset Site) (s : ℕ) (q : Site) : Prop :=
  q ∉ kids (roots s ∪ Q s)

def FreeRunAt (Q roots : ℕ → Finset Site) (s : ℕ) (x : Site) (l : ℕ) : Prop :=
  avIvl x l ∪ avIvl (sh x) l ⊆ Q (s + 1) ∧ ∀ q ∈ avIvl x l ∪ avIvl (sh x) l, ¬ OrphanAt Q roots s q

theorem free_run_sub_kids {Q roots : ℕ → Finset Site} {s : ℕ} {x : Site} {l : ℕ}
    (h : FreeRunAt Q roots s x l) : avIvl x l ∪ avIvl (sh x) l ⊆ kids (roots s ∪ Q s) := by
  intro q hq
  have h1 := h.2 q hq
  unfold OrphanAt at h1
  exact not_not.1 h1

theorem mem_avIvl_self (x : Site) {l : ℕ} (hl : 0 < l) : x ∈ avIvl x l :=
  mem_avIvl.2 ⟨0, hl, by rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]⟩

theorem free_run_parents_two_runs {Q roots : ℕ → Finset Site} {s : ℕ} {x : Site} {l : ℕ}
    (hl : 1 ≤ l) (h : FreeRunAt Q roots s x l) :
    ∃ p ∈ roots s ∪ Q s, ∃ p' ∈ roots s ∪ Q s, ∃ b b' : Bool, step p b = x ∧ step p' b' = sh x ∧
      ∀ (y : Site) (m : ℕ), m ≤ 511 →
        ¬ (p ∈ avIvl y m ∪ avIvl (sh y) m ∧ p' ∈ avIvl y m ∪ avIvl (sh y) m) := by
  have hk := free_run_sub_kids h
  have hx : x ∈ avIvl x l ∪ avIvl (sh x) l := Finset.mem_union_left _ (mem_avIvl_self x hl)
  have hsx : sh x ∈ avIvl x l ∪ avIvl (sh x) l := Finset.mem_union_right _ (mem_avIvl_self (sh x) hl)
  obtain ⟨p, hp, b, hb⟩ := (mem_kids _ _).1 (hk hx)
  obtain ⟨p', hp', b', hb'⟩ := (mem_kids _ _).1 (hk hsx)
  refine ⟨p, hp, p', hp', b, b', hb, hb', ?_⟩
  intro y m hm ⟨h1, h2⟩
  exact antipodal_kids_two_runs hm (by rw [hb, hb']) h1 h2

#print axioms free_run_parents_two_runs
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
