import Uniform2752InteriorJ3Entries

/-! The packed entries of a key and their reference counterparts.
`entriesP_spec`: on `some`, the gaps are `keyGaps` in decreasing order and every
entry packs the reference levels of its profile. `bestAt_eq` and `bestZero_eq`:
the reference running maxima at rate `r` are `refB` and `refZ` of the entries. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef

def seqE : List (Nat × List (Option Nat)) → Option (List (Nat × List Nat))
  | [] => some []
  | (g, l) :: rest =>
    match seqO l, seqE rest with
    | some l', some r' => some ((g, l') :: r')
    | _, _ => none

def entriesP (W V : Nat) (menu R : List Nat) (q caps0 i m eta' : Nat) : Option (List (Nat × List Nat)) :=
  seqE ((keyGaps q caps0 m eta').map fun g => (g, profVec W V menu R q i m g (demand caps0 g eta')))

theorem kLoop_length (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) :
    ∀ f k hi (acc : List (Option Nat)), acc.length = CUT + 1 - min i CUT →
      (kLoop W V menu R q i m g c f k hi acc).length = CUT + 1 - min i CUT := by
  intro f
  induction f with
  | zero => intro k hi acc h; exact h
  | succ f ih =>
    intro k hi acc h
    unfold kLoop
    simp only
    have hl : (List.zipWith addO acc (stageVec W V menu R i m g c k (loAt q m g c k) hi)).length =
        CUT + 1 - min i CUT := by simp [stageVec, h]
    split_ifs
    · exact ih _ _ _ hl
    · exact hl

theorem levels_length (i : Nat) (t : Tail) : (levels i t).length = CUT + 1 - min i CUT := by
  obtain ⟨k, d, num, den⟩ := t
  rw [levels_eq]; simp

theorem refLevels_length (q i m g : Nat) (c : Int) (r : Nat) (feas : Feas q m c) :
    (refLevels q i m g c r).length = CUT + 1 - min i CUT := by
  unfold refLevels small
  rw [if_neg feas]
  exact levels_length i _

theorem mem_keyGaps (q caps0 m eta' g : Nat) (h : g ∈ keyGaps q caps0 m eta') :
    Feas q m (demand caps0 g eta') := by
  unfold keyGaps at h
  split at h
  · simp at h
  · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.2

theorem seqE_spec : ∀ (L : List (Nat × List (Option Nat))) (full : List (Nat × List Nat)), seqE L = some full →
    full.map (·.1) = L.map (·.1) ∧ ∀ e ∈ full, ∃ l ∈ L, l.1 = e.1 ∧ seqO l.2 = some e.2 := by
  intro L
  induction L with
  | nil => intro full h; cases h; simp
  | cons x L ih =>
    intro full h
    obtain ⟨g, l⟩ := x
    unfold seqE at h
    split at h
    · next l' r' h1 h2 =>
      cases h
      obtain ⟨e1, e2⟩ := ih r' h2
      refine ⟨by simp [e1], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(g, l), by simp, rfl, h1⟩
      · obtain ⟨l0, hl0, h3, h4⟩ := e2 e he
        exact ⟨l0, by simp [hl0], h3, h4⟩
    · cases h

/-- The reference levels of the profile with gap `g` of key `(m, eta)`. -/
def keyLV (q caps0 i m eta' : Nat) (r g : Nat) : List Nat := refLevels q i m g (demand caps0 g eta') r

theorem entriesP_spec (W V : Nat) (hW : 0 < W) (menu R : List Nat) (q caps0 i m eta' : Nat)
    (hR : ∀ r ∈ R, r < 61) (full : List (Nat × List Nat)) (h : entriesP W V menu R q caps0 i m eta' = some full) :
    full.map (·.1) = keyGaps q caps0 m eta' ∧
      ∀ e ∈ full, Packs W V (CUT + 1 - min i CUT) R e.2 fun r => keyLV q caps0 i m eta' r e.1 := by
  obtain ⟨e1, e2⟩ := seqE_spec _ full h
  refine ⟨by rw [e1, List.map_map]; exact List.map_id _, fun e he => ?_⟩
  obtain ⟨l, hl, h1, h2⟩ := e2 e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
  simp only at h1
  subst h1
  have feas := mem_keyGaps q caps0 m eta' _ hg
  obtain ⟨s1, s2⟩ := seqO_spec _ _ h2
  have plen : (profVec W V menu R q i m e.1 (demand caps0 e.1 eta')).length = CUT + 1 - min i CUT :=
    kLoop_length W V menu R q i m _ _ _ _ _ _ (by simp)
  refine ⟨by rw [s1, plen], fun r _ => refLevels_length q i m _ _ r feas, fun jj hj => ?_, fun r hr jj hj => ?_⟩
  · have := s2 jj (by rw [plen]; exact hj)
    exact (profVec_spec W V hW menu R q i m e.1 _ hR feas jj _ this).1
  · have := s2 jj (by rw [plen]; exact hj)
    exact (profVec_spec W V hW menu R q i m e.1 _ hR feas jj _ this).2 r hr

end Uniform2752InteriorJ3
