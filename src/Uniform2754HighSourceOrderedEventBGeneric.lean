import Uniform2754HighSourceOrderedEventBStatus
import Uniform2754HighSourceOrderedEventRatio
/-!
The b-process rows (amine-s1), second half.  DRAFT, UNTESTED (not built).  No `sorry`.  Leaf lemmas and alias bounds are hypotheses.

Generic lemmas over a `CondData` whose readouts are `Prod.snd` / `Prod.fst` and whose default row is the companion row `compDflt`:
* `m_zero_of_ne_c` : on a history of mass 0 and status `!= c`, every pushforward mass is 0.
* `abs_row_zero` : if every ticket of a history goes to `(update bits d false, s)` (an absorbing status `s != c`), every other pushforward mass is 0.
* `c_row_pos` / `c_row_zero` : the companion row, exactly `1/2` and `1/2`, from the two successors `compU` / `compV`.
Then the b-process `bData`, its leaf hypotheses `BLeaf`, the mass of the all-false history (`b_base_mass`, ruling (C)) and `bBounds`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

section Generic
variable (D : CondData Ticket (Res × St)) (pat : Pat)

theorem m_zero_of_ne_c (hst : D.stat = Prod.snd) (hpre : D.pre = Prod.fst) (hdflt : D.dflt = compDflt pat)
    (d : Fin 4) (h : Res × St) (hne : h.2 ≠ St.c) (hM : D.M d.val h = 0) (σ : St) (b : Bool) :
    D.step.m d h σ b = 0 := by
  rw [CondData.m_zero _ d h hM]
  refine Finset.sum_eq_zero fun h' _ => ?_
  have : D.dflt d h h' = 0 := by
    rw [hdflt]
    simp [compDflt, hne]
  rw [this]
  simp

theorem abs_row_zero (hst : D.stat = Prod.snd) (hpre : D.pre = Prod.fst) (hdflt : D.dflt = compDflt pat)
    (d : Fin 4) (h : Res × St) (s : St) (hs : h.2 = s) (hsne : s ≠ St.c)
    (habs : ∀ y, D.W y → D.hist d.val y = h → D.hist (d.val + 1) y = (Function.update h.1 d false, s))
    (σ : St) (b : Bool) (hne : ¬ (σ = s ∧ b = false)) : D.step.m d h σ b = 0 := by
  by_cases hM : D.M d.val h = 0
  · exact m_zero_of_ne_c D pat hst hpre hdflt d h (by rw [hs]; exact hsne) hM σ b
  · rw [CondData.m_pos _ d h hM]
    have : probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.stat (D.hist (d.val + 1) y) = σ ∧
        D.pre (D.hist (d.val + 1) y) d = b) = 0 := by
      refine prob_zero _ fun y hy => ?_
      obtain ⟨hW, hh, hσ, hb⟩ := hy
      have e := habs y hW hh
      rw [hst, e] at hσ
      rw [hpre, e] at hb
      simp at hσ hb
      exact hne ⟨hσ.symm, hb⟩
    rw [this, zero_div]

theorem c_row_zero (hst : D.stat = Prod.snd) (hpre : D.pre = Prod.fst) (hdflt : D.dflt = compDflt pat)
    (d : Fin 4) (h : Res × St) (hc : h.2 = St.c) (hM : D.M d.val h = 0) (σ : St) (b : Bool) :
    D.step.m d h σ b = compRow pat d σ b := by
  rw [CondData.m_zero _ d h hM, hst, hpre, hdflt]
  have e : ∀ h' : Res × St, (if h'.2 = σ ∧ h'.1 d = b then compDflt pat d h h' else 0) =
      (if h' = compU d h then (if St.x = σ ∧ true = b then (1 : ℚ) / 2 else 0) else 0) +
        (if h' = compV pat d h then (if St.c = σ ∧ pat d = b then (1 : ℚ) / 2 else 0) else 0) := by
    intro h'
    have hne : compU d h ≠ compV pat d h := by simp [compU, compV]
    by_cases h1 : h' = compU d h
    · have h2 : h' ≠ compV pat d h := fun e => hne (h1.symm.trans e)
      rw [if_pos h1, if_neg h2, add_zero]
      subst h1
      simp [compDflt, hc, hne, compU, compV]
    · by_cases h2 : h' = compV pat d h
      · rw [if_neg h1, if_pos h2, zero_add]
        subst h2
        simp [compDflt, hc, hne.symm, compV, compU]
      · rw [if_neg h1, if_neg h2]
        simp [compDflt, hc, h1, h2]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [compRow]

variable (k : Fin 3) (x : Ticket) (t0 : ℕ)

theorem c_row_pos (hst : D.stat = Prod.snd) (hpre : D.pre = Prod.fst) (ht : t0 + 4 < 46)
    (hexp : ∀ (d : Fin 4) (h : Res × St), Exposed k (t0 + d.val) (fun y => D.W y ∧ D.hist d.val y = h))
    (hU : ∀ (d : Fin 4) (y : Ticket) (h : Res × St), D.W y → D.hist d.val y = h → h.2 = St.c →
      Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val)) → D.hist (d.val + 1) y = compU d h)
    (hV : ∀ (d : Fin 4) (y : Ticket) (h : Res × St), D.W y → D.hist d.val y = h → h.2 = St.c →
      Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val) → D.hist (d.val + 1) y = compV pat d h)
    (d : Fin 4) (h : Res × St) (hc : h.2 = St.c) (hM : D.M d.val h ≠ 0) (σ : St) (b : Bool) :
    D.step.m d h σ b = compRow pat d σ b := by
  have hd4 : d.val < 4 := d.isLt
  rw [CondData.m_pos _ d h hM, hst, hpre]
  have hM' : probability (fun y => D.W y ∧ D.hist d.val y = h) ≠ 0 := hM
  have hMe : D.M d.val h = probability (fun y => D.W y ∧ D.hist d.val y = h) := rfl
  have hex := hexp d h
  have hcases : ∀ y : Ticket, Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val)) ∨
      Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val) := by
    intro y
    cases ha : Event.turn y (t0 + d.val) <;> cases hb : Event.turn x (t0 + d.val) <;> simp
  have hU2 : (compU d h).2 = St.x := rfl
  have hV2 : (compV pat d h).2 = St.c := rfl
  have hU1 : (compU d h).1 d = true := by simp [compU]
  have hV1 : (compV pat d h).1 d = pat d := by simp [compV]
  by_cases hA : St.x = σ ∧ true = b
  · obtain ⟨rfl, rfl⟩ := hA
    have hN : probability (fun y => D.W y ∧ D.hist d.val y = h ∧
        (D.hist (d.val + 1) y).2 = St.x ∧ (D.hist (d.val + 1) y).1 d = true) =
        probability (fun y => (D.W y ∧ D.hist d.val y = h) ∧
          Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val))) := by
      refine prob_congr fun y => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rcases hcases y with e | e
        · exact e
        · have := hV d y h h1 h2 hc e
          rw [this, hV2] at h3
          exact absurd h3 (by simp)
      · rintro ⟨⟨h1, h2⟩, e⟩
        have := hU d y h h1 h2 hc e
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [this, hU2]
        · rw [this, hU1]
    rw [hN, turnExact hex (by omega) _]
    have : compRow pat d St.x true = (1 : ℚ) / 2 := by simp [compRow]
    rw [this, hMe, div_eq_iff hM']
    ring
  · by_cases hB : St.c = σ ∧ pat d = b
    · obtain ⟨rfl, rfl⟩ := hB
      have hN : probability (fun y => D.W y ∧ D.hist d.val y = h ∧
          (D.hist (d.val + 1) y).2 = St.c ∧ (D.hist (d.val + 1) y).1 d = pat d) =
          probability (fun y => (D.W y ∧ D.hist d.val y = h) ∧
            Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val)) := by
        refine prob_congr fun y => ?_
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases hcases y with e | e
          · have := hU d y h h1 h2 hc e
            rw [this, hU2] at h3
            exact absurd h3 (by simp)
          · exact e
        · rintro ⟨⟨h1, h2⟩, e⟩
          have := hV d y h h1 h2 hc e
          refine ⟨h1, h2, ?_, ?_⟩
          · rw [this, hV2]
          · rw [this, hV1]
      rw [hN, turnExact hex (by omega) _]
      have : compRow pat d St.c (pat d) = (1 : ℚ) / 2 := by simp [compRow]
      rw [this, hMe, div_eq_iff hM']
      ring
    · have hN : probability (fun y => D.W y ∧ D.hist d.val y = h ∧
          (D.hist (d.val + 1) y).2 = σ ∧ (D.hist (d.val + 1) y).1 d = b) = 0 := by
        refine prob_zero _ fun y hy => ?_
        obtain ⟨h1, h2, h3, h4⟩ := hy
        rcases hcases y with e | e
        · have := hU d y h h1 h2 hc e
          rw [this, hU2] at h3
          rw [this, hU1] at h4
          exact hA ⟨h3, h4⟩
        · have := hV d y h h1 h2 hc e
          rw [this, hV2] at h3
          rw [this, hV1] at h4
          exact hB ⟨h3, h4⟩
      rw [hN, zero_div]
      unfold compRow
      rw [if_neg hA, if_neg hB]
      norm_num

end Generic

#print axioms abs_row_zero
#print axioms c_row_pos
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
