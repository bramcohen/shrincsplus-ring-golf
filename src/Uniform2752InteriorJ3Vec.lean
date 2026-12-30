import Uniform2752InteriorJ3Select

/-! The packed level vector of one profile `(m, g, c)`: the stages summed with
their intervals (InteriorLoadBound2752 sections 2 and 3). `profVec_spec`: each
row that is `some P` has in every lane the row of the reference `levels` of
`small` at that lane's rate, below `2 ^ V`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Finset

def addO : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

theorem getD_zip_addO : ∀ (a b : List (Option Nat)) (jj P : Nat),
    (List.zipWith addO a b).getD jj none = some P →
      ∃ x y, a.getD jj none = some x ∧ b.getD jj none = some y ∧ P = x + y := by
  intro a
  induction a with
  | nil => intro b jj P h; simp at h
  | cons x a ih =>
    intro b jj P h
    cases b with
    | nil => simp at h
    | cons y b =>
      cases jj with
      | zero =>
        simp only [List.zipWith_cons_cons, List.getD_cons_zero] at h ⊢
        unfold addO at h
        split at h
        · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
        · cases h
      | succ jj =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ] at h ⊢
        exact ih b jj P h

/-- The rows of one stage. -/
def stageVec (W V : Nat) (menu R : List Nat) (i m g : Nat) (c : Int) (k lo hi : Nat) : List (Option Nat) :=
  (List.range (CUT + 1 - min i CUT)).map fun jj => stageRow W V menu R i m g c k lo hi (min i CUT + jj)

def kLoop (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) :
    Nat → Nat → Nat → List (Option Nat) → List (Option Nat)
  | 0, _, _, acc => acc
  | f + 1, k, hi, acc =>
    let acc' := List.zipWith addO acc (stageVec W V menu R i m g c k (loAt q m g c k) hi)
    if k < KOf q m c then kLoop W V menu R q i m g c f (k + 1) (min hi (U m g (dOf g) c k)) acc'
    else acc'

/-- The packed rows of a profile. -/
def profVec (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) : List (Option Nat) :=
  kLoop W V menu R q i m g c (KOf q m c + 1) 0 61 (List.replicate (CUT + 1 - min i CUT) (some 0))

/-- The lane of stage `k` at rate `r`, row `h`. -/
def laneK (q i m g : Nat) (c : Int) (k r h : Nat) : Nat :=
  if loAt q m g c k ≤ r ∧ r < hiAt m g c k then refRow i m g c k r h else 0

theorem zip_map_add (f g : Nat → Nat) : ∀ (R : List Nat),
    List.zipWith (· + ·) (R.map f) (R.map g) = R.map fun r => f r + g r := by
  intro R; induction R with
  | nil => rfl
  | cons r R ih => simp [ih]

theorem kLoop_spec (W V : Nat) (hW : 0 < W) (menu R : List Nat) (q i m g : Nat) (c : Int) (jj : Nat) :
    ∀ f k acc P, k + f = KOf q m c + 1 →
      (kLoop W V menu R q i m g c f k (hiAt m g c k) acc).getD jj none = some P →
      ∃ P0, acc.getD jj none = some P0 ∧
        P = P0 + pk W (R.map fun r => ∑ k' ∈ Ico k (KOf q m c + 1), laneK q i m g c k' r (min i CUT + jj)) ∧
        ∀ r ∈ R, ∀ k' ∈ Ico k (KOf q m c + 1), laneK q i m g c k' r (min i CUT + jj) < 2 ^ V := by
  intro f
  induction f with
  | zero =>
    intro k acc P e h
    refine ⟨P, h, ?_, fun r _ k' hk' => ?_⟩
    · rw [show Ico k (KOf q m c + 1) = ∅ by simp; omega]
      simp only [sum_empty]
      rw [pk_zeros W _ (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl), Nat.add_zero]
    · simp at hk'; omega
  | succ f ih =>
    intro k acc P e h
    unfold kLoop at h
    simp only at h
    set acc' := List.zipWith addO acc (stageVec W V menu R i m g c k (loAt q m g c k) (hiAt m g c k))
    -- the stage's own row
    have step : ∀ Q, acc'.getD jj none = some Q → ∃ P0 P1, acc.getD jj none = some P0 ∧
        Q = P0 + P1 ∧ P1 = pk W (R.map fun r => laneK q i m g c k r (min i CUT + jj)) ∧
        ∀ r ∈ R, laneK q i m g c k r (min i CUT + jj) < 2 ^ V := by
      intro Q hQ
      obtain ⟨x, y, hx, hy, rfl⟩ := getD_zip_addO _ _ jj Q hQ
      have hjj : jj < CUT + 1 - min i CUT := by
        by_contra hn
        rw [List.getD_eq_default _ _ (by simp [stageVec]; omega)] at hy
        cases hy
      unfold stageVec at hy
      rw [List.getD_eq_getElem _ _ (by simpa using hjj), List.getElem_map, List.getElem_range] at hy
      obtain ⟨e1, e2⟩ := stageRow_eq W V hW menu R i m g c k _ _ _ y hy
      exact ⟨x, y, hx, rfl, e1, e2⟩
    have split : ∀ r, ∑ k' ∈ Ico k (KOf q m c + 1), laneK q i m g c k' r (min i CUT + jj) =
        laneK q i m g c k r (min i CUT + jj) +
          ∑ k' ∈ Ico (k + 1) (KOf q m c + 1), laneK q i m g c k' r (min i CUT + jj) :=
      fun r => sum_eq_sum_Ico_succ_bot (by omega) _
    split_ifs at h with hk
    · have hhi : min (hiAt m g c k) (U m g (dOf g) c k) = hiAt m g c (k + 1) := rfl
      rw [hhi] at h
      obtain ⟨Q, hQ, hP, hb⟩ := ih (k + 1) acc' P (by omega) h
      obtain ⟨P0, P1, h0, rfl, rfl, hb1⟩ := step Q hQ
      refine ⟨P0, h0, ?_, ?_⟩
      · rw [hP, Nat.add_assoc, pk_add W _ _ (by simp), zip_map_add]
        congr 2
        apply List.map_congr_left; intro r _; rw [split r]
      · intro r hr k' hk'
        rcases Nat.eq_or_lt_of_le (mem_Ico.mp hk').1 with rfl | lt
        · exact hb1 r hr
        · exact hb r hr k' (mem_Ico.mpr ⟨lt, (mem_Ico.mp hk').2⟩)
    · have hK : k = KOf q m c := by omega
      obtain ⟨P0, P1, h0, rfl, rfl, hb1⟩ := step P h
      refine ⟨P0, h0, ?_, ?_⟩
      · congr 2
        apply List.map_congr_left; intro r _
        rw [split r, show Ico (k + 1) (KOf q m c + 1) = ∅ by simp; omega, sum_empty, Nat.add_zero]
      · intro r hr k' hk'
        have : k' = k := by simp at hk'; omega
        rw [this]; exact hb1 r hr

theorem sum_laneK (q i m g : Nat) (c : Int) (r h : Nat) (hr : r < 61) :
    ∑ k ∈ range (KOf q m c + 1), laneK q i m g c k r h = refRow i m g c (sel q m g c r) r h := by
  rw [sum_eq_single (sel q m g c r)]
  · have hin := in_sel q m g c r hr
    unfold InStage at hin
    unfold laneK; rw [if_pos hin]
  · intro k hk ne
    unfold laneK
    rw [if_neg fun (hin : loAt q m g c k ≤ r ∧ r < hiAt m g c k) =>
      ne (sel_unique q m g c r k hr (by simp at hk; omega) hin)]
  · intro h; exact absurd (mem_range.mpr (by have := (sel_spec q m g c r hr).1; omega)) h

/-- The rows of a profile's packed vector, lane by lane. -/
theorem profVec_spec (W V : Nat) (hW : 0 < W) (menu R : List Nat) (q i m g : Nat) (c : Int)
    (hR : ∀ r ∈ R, r < 61) (feas : ¬ (q < m ∨ (8 * (q - m) : Int) < c)) (jj P : Nat)
    (h : (profVec W V menu R q i m g c).getD jj none = some P) :
    P = pk W (R.map fun r => (refLevels q i m g c r).getD jj 0) ∧
      ∀ r ∈ R, (refLevels q i m g c r).getD jj 0 < 2 ^ V := by
  unfold profVec at h
  obtain ⟨P0, h0, hP, hb⟩ := kLoop_spec W V hW menu R q i m g c jj _ 0 _ P (by omega) h
  have hjj : jj < CUT + 1 - min i CUT := by
    by_contra hn
    rw [List.getD_eq_default _ _ (by simp; omega)] at h0
    cases h0
  rw [List.getD_eq_getElem _ _ (by simpa using hjj), List.getElem_replicate] at h0
  cases h0
  have lane : ∀ r ∈ R, ∑ k' ∈ Ico 0 (KOf q m c + 1), laneK q i m g c k' r (min i CUT + jj) =
      (refLevels q i m g c r).getD jj 0 := by
    intro r hr
    rw [← range_eq_Ico, sum_laneK q i m g c r _ (hR r hr), refRow_sel q m g c i r jj (hR r hr) feas hjj]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hP, Nat.zero_add]; congr 1; exact List.map_congr_left lane
  · rw [← lane r hr, ← range_eq_Ico, sum_laneK q i m g c r _ (hR r hr)]
    have := hb r hr (sel q m g c r) (mem_Ico.mpr ⟨Nat.zero_le _, by have := (sel_spec q m g c r (hR r hr)).1; omega⟩)
    have hin := in_sel q m g c r (hR r hr)
    unfold InStage at hin
    unfold laneK at this
    rwa [if_pos hin] at this

end Uniform2752InteriorJ3
