import Uniform2752InteriorJ3Stage

/-! The stage a rate selects (InteriorLoadBound2752 section 2). The interval of
stage `k` is `[loAt k, hiAt k)`, with `hiAt` the running minimum of the earlier
thresholds. Every rate below 61 lies in exactly one interval, that of the stage
`small` stops at (`sel_spec`, `sel_unique`), and there the reference row value is
the row of `levels` (`refRow_sel`). -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Finset

variable (q m g : Nat) (c : Int)

def dOf (g : Nat) : Nat := max 1 (4 * g * T)

def hiAt : Nat → Nat
  | 0 => 61
  | k + 1 => min (hiAt k) (U m g (dOf g) c k)

def loAt (k : Nat) : Nat := if k < KOf q m c then U m g (dOf g) c k else 0

theorem lt_hiAt (r : Nat) : ∀ k, r < hiAt m g c k ↔ r < 61 ∧ ∀ j < k, r < U m g (dOf g) c j := by
  intro k
  induction k with
  | zero => simp [hiAt]
  | succ k ih =>
    simp only [hiAt, lt_min_iff, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h2 j hj
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj => h2 j (by omega)⟩, h2 k (by omega)⟩

/-- Rate `r` is in the interval of stage `k`. -/
def InStage (k r : Nat) : Prop := loAt q m g c k ≤ r ∧ r < hiAt m g c k

theorem exists_stop (r : Nat) : ∃ k, k ≤ KOf q m c ∧ (k < KOf q m c → U m g (dOf g) c k ≤ r) :=
  ⟨KOf q m c, le_rfl, fun h => absurd h (lt_irrefl _)⟩

open Classical in
/-- The stage of rate `r`. -/
noncomputable def sel (r : Nat) : Nat := Nat.find (exists_stop q m g c r)

theorem sel_spec (r : Nat) (hr : r < 61) :
    sel q m g c r ≤ KOf q m c ∧ (sel q m g c r < KOf q m c → U m g (dOf g) c (sel q m g c r) ≤ r) ∧
      (∀ j < sel q m g c r, r < U m g (dOf g) c j) := by
  classical
  have h := Nat.find_spec (exists_stop q m g c r)
  refine ⟨h.1, h.2, fun j hj => ?_⟩
  have hmin := Nat.find_min (exists_stop q m g c r) hj
  have hjK : j ≤ KOf q m c := le_trans hj.le h.1
  push Not at hmin
  have := hmin hjK
  omega

theorem in_sel (r : Nat) (hr : r < 61) : InStage q m g c (sel q m g c r) r := by
  obtain ⟨h1, h2, h3⟩ := sel_spec q m g c r hr
  refine ⟨?_, (lt_hiAt m g c r _).mpr ⟨hr, h3⟩⟩
  unfold loAt
  split_ifs with h
  · exact h2 h
  · exact Nat.zero_le _

theorem sel_unique (r k : Nat) (hr : r < 61) (hk : k ≤ KOf q m c) (h : InStage q m g c k r) :
    k = sel q m g c r := by
  classical
  obtain ⟨hlo, hhi⟩ := h
  have hhi' := ((lt_hiAt m g c r k).mp hhi).2
  have hk' : k < KOf q m c → U m g (dOf g) c k ≤ r := by
    intro hl; unfold loAt at hlo; rw [if_pos hl] at hlo; exact hlo
  have le : sel q m g c r ≤ k := Nat.find_min' _ ⟨hk, hk'⟩
  obtain ⟨_, h2, _⟩ := sel_spec q m g c r hr
  by_contra ne
  have lt : sel q m g c r < k := lt_of_le_of_ne le (Ne.symm ne)
  have := hhi' _ lt
  have := h2 (by omega)
  omega

/-- The reference levels of the profile at rate `r`. -/
def refLevels (q i m g : Nat) (c : Int) (r : Nat) : List Nat :=
  match small q r m c g with
  | some t => levels i t
  | none => []

/-- At its own stage the reference row value is the row of `levels`. -/
theorem refRow_sel (i r jj : Nat) (hr : r < 61) (feas : ¬ (q < m ∨ (8 * (q - m) : Int) < c))
    (hjj : jj < CUT + 1 - min i CUT) :
    refRow i m g c (sel q m g c r) r (min i CUT + jj) =
      (refLevels q i m g c r).getD jj 0 := by
  obtain ⟨h1, h2, h3⟩ := sel_spec q m g c r hr
  unfold refLevels
  rw [small_eq q r m g c _ hr feas h1 h2 h3]
  dsimp only
  rw [levels_eq, List.getD_eq_getElem _ _ (by simpa using hjj), List.getElem_map, List.getElem_range]
  rfl

end Uniform2752InteriorJ3
