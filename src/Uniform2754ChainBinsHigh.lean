import Uniform2754ChainBinsOne
import Uniform2754ChainBinsConvolve
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L : Finset H}

def overflow (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) (k m : ℕ) :=
  mix (15/16) (1/16) (no u b) (yes u b) k m (survivalCost d T k m) 0

theorem highEq (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older)
    (l : L ⊆ Group.pool s .fresh) (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    scalarBill u b s A W L d T false =
      overflow u b d T (population s .center) (A.card+W.card+L.card) := by
  let C := Group.pool s .center
  let B := A ∪ W ∪ L
  let P := roster s A W L
  have cp : P = C ∪ B := by simp [P,C,B,roster,union_assoc]
  have inside (j : H) (h : j ∈ B) : s j = .free ∨ s j = .fresh ∨ s j = .older := by
    rcases mem_union.mp h with q|q
    · rcases mem_union.mp q with e|e
      · exact .inl (mem_filter.mp (a e)).2
      exact .inr (.inr (mem_filter.mp (w e)).2)
    exact .inr (.inl (mem_filter.mp (l q)).2)
  have dis : Disjoint C B := by
    apply disjoint_left.mpr
    intro j hj y
    have h := inside j y
    rw [(mem_filter.mp hj).2] at h
    simp at h
  have c : C.card = population s .center := rfl
  have m : B.card = A.card+W.card+L.card := by
    have h := rosterCard a w l
    rw [←show P = roster s A W L by rfl,cp,card_union_of_disjoint dis,c] at h
    omega
  let Q := fun j => part u b (s j) (j ∈ P)
  have f (j) (h : j ∈ C) : Q j False = 15/16 ∧ Q j True = 1/16 := by
    have z : j ∈ P := cp ▸ mem_union_left _ h
    simp only [Q,(mem_filter.mp h).2,z]
    exact ⟨by simpa using follower u b false,by simpa using follower u b true⟩
  have g (j) (h : j ∈ B) : Q j False = no u b ∧ Q j True = yes u b := by
    have z : j ∈ P := cp ▸ mem_union_right _ h
    simp only [Q,z]
    exact ⟨by simpa using arrival u b (inside j h) false,by simpa using arrival u b (inside j h) true⟩
  have q (j) (hc : j ∉ C) (ha : j ∉ B) : Q j False = 1 ∧ Q j True = 0 := by
    have n : s j ≠ .center := fun e => hc (mem_filter.mpr ⟨mem_univ _,e⟩)
    have z : j ∉ P := by simp [cp,hc,ha]
    simp only [Q,z]
    exact ⟨by simpa using quietPart u b n false,by simpa using quietPart u b n true⟩
  rw [high a w l]
  refine (counts Q C B dis _ _ _ _ f g q univ _).trans ?_
  rw [univ_inter,univ_inter,c,m]
  rfl

theorem radius {d : ℚ} {T z : ℕ → ℚ} {cut : ℕ}
    (large : ∀ m ≤ (Group.pool s .free).card + (Group.pool s .older).card + (Group.pool s .fresh).card,
      cut < population s .center + m → overflow u b d T (population s .center) m ≤ z m)
    (small : ∀ (A W L : Finset H), A ⊆ Group.pool s .free → W ⊆ Group.pool s .older → L ⊆ Group.pool s .fresh →
      population s .center + (A.card+W.card+L.card) ≤ cut →
      scalarBill u b s A W L d T true ≤ z (A.card+W.card+L.card)) :
    Radius u b s d T z cut := by
  intro A W L a w l
  by_cases h : population s .center + (A.card+W.card+L.card) ≤ cut
  · rw [decide_eq_true h]
    exact small A W L a w l h
  rw [decide_eq_false h,highEq a w l]
  exact large _ (Nat.add_le_add (Nat.add_le_add (card_le_card a) (card_le_card w)) (card_le_card l))
    (Nat.lt_of_not_ge h)

#print axioms radius
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
