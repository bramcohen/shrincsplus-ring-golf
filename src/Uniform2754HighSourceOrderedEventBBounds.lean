import Uniform2754HighSourceOrderedEventBRows
/-!
The b-process instance, assembly (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

`bBounds` : `TrueStepBounds` for `bData`.  Rows:
* companion histories (status `c`): exactly `1/2` and `1/2` (`c_row_pos` / `c_row_zero`, successors `bData_hU` / `bData_hV`);
* departed (`x`) and pinned (`p l`) histories: absorbing (`abs_row_zero` with `BLeaf.departed` / `BLeaf.pinned_inert`);
* background histories: with a resolved bit, absorbing in `b` (`BLeaf.resolved_inert`); all-false, the alias bound divided by `1 - eps` (`b_row_le`), and the rows into `(c, 1)`, `x`, `(p, 1)` are 0 (`BLeaf.noRA`, deterministic, `BLeaf.pin_not_resolve`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

theorem bData_hU (d : Fin 4) (y : Ticket) (h : Res × St) (hh : bhist k x t0 PS y d.val = h)
    (hc : h.2 = St.c) (ht : Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val))) :
    bhist k x t0 PS y (d.val + 1) = compU d h := by
  have hs : stB k x t0 PS y d.val = St.c := (congrArg Prod.snd hh).trans hc
  have hon := (stB_c_iff k x t0 PS y d.val).mp hs
  have hon' : (Event.path k y).site (t0 + d.val) = (Event.path k x).site (t0 + d.val) := hon
  obtain ⟨_, hne⟩ := geo_diverge k x y (t0 + d.val) hon' ht
  have hne' : (Event.path k y).site (t0 + (d.val + 1)) ≠ (Event.path k x).site (t0 + (d.val + 1)) := by
    simpa [Nat.add_assoc] using hne
  refine Prod.ext ?_ ?_
  · rw [bhist_succ_bits k x t0 PS d y, decide_eq_true (resolves_diverge k x y _ hon' ht), hh]
    rfl
  · show stB k x t0 PS y (d.val + 1) = St.x
    rw [succ_from_c k x t0 PS y d.val hon, if_neg]
    exact fun hon2 => hne' hon2

theorem bData_hV (d : Fin 4) (y : Ticket) (pat : Pat) (h : Res × St)
    (hh : bhist k x t0 PS y d.val = h) (hc : h.2 = St.c)
    (ht : Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val))
    (hw : pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val))) :
    bhist k x t0 PS y (d.val + 1) = compV pat d h := by
  have hs : stB k x t0 PS y d.val = St.c := (congrArg Prod.snd hh).trans hc
  have hon := (stB_c_iff k x t0 PS y d.val).mp hs
  have hon' : (Event.path k y).site (t0 + d.val) = (Event.path k x).site (t0 + d.val) := hon
  have hsucc := geo_follow k x y (t0 + d.val) hon' ht
  have hon2 : onS k x y (t0 + (d.val + 1)) := by
    unfold onS
    simpa [Nat.add_assoc] using hsucc
  have hr := resolves_follow_iff k x y _ hon' ht
  have hdec : decide (resolves k x y (t0 + d.val)) = pat d := by
    rw [hw]; exact decide_eq_decide.mpr hr
  refine Prod.ext ?_ ?_
  · rw [bhist_succ_bits k x t0 PS d y, hdec, hh]
    rfl
  · show stB k x t0 PS y (d.val + 1) = St.c
    rw [succ_from_c k x t0 PS y d.val hon, if_pos hon2]

theorem bBounds {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (ρres ρarr : Fin 4 → ℚ) (ρpin : Fin 4 → Fin 4 → ℚ) (η : ℕ → ℚ)
    (hρres : ∀ d, 0 ≤ ρres d) (hρarr : ∀ d, 0 ≤ ρarr d) (hρpin : ∀ d e, 0 ≤ ρpin d e)
    (hres : ∀ d : Fin 4, probability (fun y => Hi y ∧ resolves k x y (t0 + d.val)) ≤ probability Hi * ρres d)
    (harr : ∀ d : Fin 4, probability (fun y => Hi y ∧ onS k x y (t0 + (d.val + 1))) ≤ probability Hi * ρarr d)
    (hpin : ∀ (d e : Fin 4), probability (fun y => Hi y ∧
        (Event.path k y).site (t0 + (d.val + 1)) ∈ PS e (t0 + (d.val + 1))) ≤ probability Hi * ρpin d e)
    (hbad : ∀ j, j < 4 → probability (fun y => Hi y ∧ badE k x t0 PS y j) ≤ probability Hi * η j)
    (heps : ∀ d : Fin 4, epsB η d < 1)
    (hα : ∀ d, ρres d / (1 - epsB η d) ≤ Rw.alpha d)
    (hβ : ∀ d, ρarr d / (1 - epsB η d) ≤ Rw.beta d)
    (hπ : ∀ d e, ρpin d e / (1 - epsB η d) ≤ Rw.pin d e) :
    TrueStepBounds (bData k x t0 PS Hi pat).step Rw pat := by
  have hst : (bData k x t0 PS Hi pat).stat = Prod.snd := rfl
  have hpre : (bData k x t0 PS Hi pat).pre = Prod.fst := rfl
  have hdflt : (bData k x t0 PS Hi pat).dflt = compDflt pat := rfl
  have hd4 : ∀ d : Fin 4, d.val < 4 := fun d => d.isLt
  -- companion rows
  have hcm : ∀ (d : Fin 4) (h : Res × St), h.2 = St.c → ∀ (σ : St) (b : Bool),
      (bData k x t0 PS Hi pat).step.m d h σ b = compRow pat d σ b := by
    intro d h hc σ b
    by_cases hM : (bData k x t0 PS Hi pat).M d.val h = 0
    · exact c_row_zero _ pat hst hpre hdflt d h hc hM σ b
    · refine c_row_pos _ pat k x t0 hst hpre ht
        (fun d h => exposed_bhist k x t0 PS hexp d.val (by have := d.isLt; omega) h) ?_ ?_ d h hc hM σ b
      · intro d y h hW hh hc' e
        exact bData_hU k x t0 PS d y h hh hc' e
      · intro d y h hW hh hc' e
        exact bData_hV k x t0 PS d y pat h hh hc' e (hwin y d hW)
  -- departed rows
  have hxr : ∀ (d : Fin 4) (h : Res × St), h.2 = St.x → ∀ (σ : St) (b : Bool),
      ¬ (σ = St.x ∧ b = false) → (bData k x t0 PS Hi pat).step.m d h σ b = 0 := by
    intro d h hx' σ b hne
    refine abs_row_zero _ pat hst hpre hdflt d h St.x hx' (by simp) ?_ σ b hne
    intro y hW hh
    have hs : stB k x t0 PS y d.val = St.x := (congrArg Prod.snd hh).trans hx'
    obtain ⟨hnr, hno⟩ := hl.departed y hW d.val d.isLt hs
    show bhist k x t0 PS y (d.val + 1) = _
    rw [bhist_succ_eq k x t0 PS d y, decide_eq_false hnr, show bhist k x t0 PS y d.val = h from hh,
      succ_from_x k x t0 PS y d.val hs hno]
  -- pinned rows
  have hpr : ∀ (d : Fin 4) (h : Res × St) (l : Fin 4), h.2 = St.p l → ∀ (σ : St) (b : Bool),
      ¬ (σ = St.p l ∧ b = false) → (bData k x t0 PS Hi pat).step.m d h σ b = 0 := by
    intro d h l hp σ b hne
    refine abs_row_zero _ pat hst hpre hdflt d h (St.p l) hp (by simp) ?_ σ b hne
    intro y hW hh
    have hs : stB k x t0 PS y d.val = St.p l := (congrArg Prod.snd hh).trans hp
    obtain ⟨hnr, hno⟩ := hl.pinned_inert y hW d.val l d.isLt hs
    show bhist k x t0 PS y (d.val + 1) = _
    rw [bhist_succ_eq k x t0 PS d y, decide_eq_false hnr, show bhist k x t0 PS y d.val = h from hh,
      succ_from_p k x t0 PS y d.val l hs hno]
  -- the zero rows of an all-false background history
  have zr : ∀ (d : Fin 4) (h : Res × St), h.2 = St.b →
      (bData k x t0 PS Hi pat).M d.val h ≠ 0 → ∀ (σ : St) (b' : Bool),
      (∀ y, Hi y → bhist k x t0 PS y d.val = h → ¬ (stB k x t0 PS y (d.val + 1) = σ ∧
        (bhist k x t0 PS y (d.val + 1)).1 d = b')) →
      (bData k x t0 PS Hi pat).step.m d h σ b' = 0 := by
    intro d h hb hM σ b' hcon
    rw [CondData.m_pos _ d h hM]
    have : probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h ∧
        (bhist k x t0 PS y (d.val + 1)).2 = σ ∧ (bhist k x t0 PS y (d.val + 1)).1 d = b') = 0 :=
      prob_zero _ fun y hy => hcon y hy.1 hy.2.1 ⟨hy.2.2.1, hy.2.2.2⟩
    show probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h ∧
        (bhist k x t0 PS y (d.val + 1)).2 = σ ∧ (bhist k x t0 PS y (d.val + 1)).1 d = b') /
      probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h) = 0
    rw [this, zero_div]
  -- classification of the background histories
  have hbcls : ∀ (d : Fin 4) (h : Res × St), h.2 = St.b →
      (∀ (σ : St) (b' : Bool), ¬ (σ = St.b ∧ b' = false) →
        (bData k x t0 PS Hi pat).step.m d h σ b' = 0) ∨
      ((∀ j, h.1 j = false) ∧ (bData k x t0 PS Hi pat).M d.val h ≠ 0) := by
    intro d h hb
    by_cases hM : (bData k x t0 PS Hi pat).M d.val h = 0
    · left
      intro σ b' _
      exact m_zero_of_ne_c _ pat hst hpre hdflt d h (by rw [hb]; simp) hM σ b'
    · by_cases hbit : ∃ j, h.1 j = true
      · left
        obtain ⟨j, hj⟩ := hbit
        intro σ b' hne
        refine abs_row_zero _ pat hst hpre hdflt d h St.b hb (by simp) ?_ σ b' hne
        intro y hW hh
        have hs : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
        have hb1 : (hist k x t0 y d.val).1 j = true := by
          have := congrArg Prod.fst hh
          exact (congrFun this j).trans hj
        have hb2 : decide (j.val < d.val ∧ resolves k x y (t0 + j.val)) = true := hb1
        have hb3 := of_decide_eq_true hb2
        obtain ⟨hnr, hno, hpn⟩ := hl.resolved_inert y hW j.val d.val hb3.1 d.isLt hb3.2 hs
        show bhist k x t0 PS y (d.val + 1) = _
        rw [bhist_succ_eq k x t0 PS d y, decide_eq_false hnr, show bhist k x t0 PS y d.val = h from hh,
          succ_from_b k x t0 PS y d.val hs, if_neg hno, hpn]
        rfl
      · right
        refine ⟨fun j => ?_, hM⟩
        cases hv : h.1 j
        · rfl
        · exact absurd ⟨j, hv⟩ hbit
  have hnn : ∀ d, 0 ≤ Rw.alpha d := fun d => (hR d).1.1
  have hnb : ∀ d, 0 ≤ Rw.beta d := fun d => (hR d).1.2.2
  have hnp : ∀ d e, 0 ≤ Rw.pin d e := fun d e => (hR d).2 e
  -- the bit written on day d
  have hbit' : ∀ (d : Fin 4) (y : Ticket),
      (bhist k x t0 PS y (d.val + 1)).1 d = decide (resolves k x y (t0 + d.val)) := by
    intro d y
    rw [bhist_succ_bits k x t0 PS d y]
    simp
  refine
    { mass := fun d h => CondData.mass_le _ d h
      b_res := ?_, b_arr := ?_, b_c1 := ?_, b_x := ?_, b_pin := ?_
      c_div := ?_, c_fol := ?_, c_oth := ?_, abs_row := ?_ }
  · intro d h hs
    have hb : h.2 = St.b := hs
    rcases hbcls d h hb with h1 | ⟨h0, hM⟩
    · rw [h1 St.b true (by simp)]; exact hnn d
    · refine le_trans (b_row_le k x t0 PS hl η hbad heps pat d h hb h0 hM St.b true
        (fun y => resolves k x y (t0 + d.val)) (ρres d) (hρres d) (hres d) ?_) (hα d)
      intro y hy hh hσ hb'
      rw [hbit'] at hb'
      exact of_decide_eq_true hb'
  · intro d h hs
    have hb : h.2 = St.b := hs
    rcases hbcls d h hb with h1 | ⟨h0, hM⟩
    · rw [h1 St.c false (by simp)]; exact hnb d
    · refine le_trans (b_row_le k x t0 PS hl η hbad heps pat d h hb h0 hM St.c false
        (fun y => onS k x y (t0 + (d.val + 1))) (ρarr d) (hρarr d) (harr d) ?_) (hβ d)
      intro y hy hh hσ hb'
      exact (stB_c_iff k x t0 PS y (d.val + 1)).mp hσ
  · intro d h hs
    have hb : h.2 = St.b := hs
    rcases hbcls d h hb with h1 | ⟨h0, hM⟩
    · exact h1 St.c true (by simp)
    · refine zr d h hb hM St.c true ?_
      intro y hy hh ⟨hσ, hb'⟩
      have hon2 := (stB_c_iff k x t0 PS y (d.val + 1)).mp hσ
      rw [hbit'] at hb'
      have hrs := of_decide_eq_true hb'
      have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
      have hnon := ((stB_b_iff k x t0 PS y d.val).mp hsy).1
      exact hl.noRA y hy d.val d.isLt hnon ⟨hrs, hon2⟩
  · intro d h hs
    have hb : h.2 = St.b := hs
    have hxz : ∀ b' : Bool, (bData k x t0 PS Hi pat).step.m d h St.x b' = 0 := by
      intro b'
      rcases hbcls d h hb with h1 | ⟨h0, hM⟩
      · exact h1 St.x b' (by simp)
      · refine zr d h hb hM St.x b' ?_
        intro y hy hh ⟨hσ, _⟩
        have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
        obtain ⟨hn1, hn2, _⟩ := (stB_b_iff k x t0 PS y d.val).mp hsy
        obtain ⟨_, j, hj, hjon⟩ := (stB_x_iff k x t0 PS y (d.val + 1)).mp hσ
        by_cases hjd : j = d.val
        · subst hjd; exact hn1 hjon
        · exact hn2 ⟨j, by omega, hjon⟩
    exact ⟨hxz false, hxz true⟩
  · intro d h e hs
    have hb : h.2 = St.b := hs
    rcases hbcls d h hb with h1 | ⟨h0, hM⟩
    · rw [h1 (St.p e) false (by simp)]
      exact ⟨hnp d e, h1 (St.p e) true (by simp)⟩
    · refine ⟨le_trans (b_row_le k x t0 PS hl η hbad heps pat d h hb h0 hM (St.p e) false
        (fun y => (Event.path k y).site (t0 + (d.val + 1)) ∈ PS e (t0 + (d.val + 1)))
        (ρpin d e) (hρpin d e) (hpin d e) ?_) (hπ d e), ?_⟩
      · intro y hy hh hσ hb'
        have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
        rw [succ_from_b k x t0 PS y d.val hsy] at hσ
        by_cases hon : onS k x y (t0 + (d.val + 1))
        · rw [if_pos hon] at hσ; exact absurd hσ (by simp)
        · rw [if_neg hon] at hσ
          cases hq : pinAt k PS y (t0 + (d.val + 1)) with
          | none => rw [hq] at hσ; exact absurd hσ (by simp [pinSt])
          | some l =>
            rw [hq] at hσ
            have hl' : l = e := by simpa [pinSt] using hσ
            subst hl'
            exact pinAt_some k PS hq
      · refine zr d h hb hM (St.p e) true ?_
        intro y hy hh ⟨hσ, hb'⟩
        have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
        rw [succ_from_b k x t0 PS y d.val hsy] at hσ
        rw [hbit'] at hb'
        have hrs := of_decide_eq_true hb'
        by_cases hon : onS k x y (t0 + (d.val + 1))
        · rw [if_pos hon] at hσ; exact absurd hσ (by simp)
        · rw [if_neg hon] at hσ
          cases hq : pinAt k PS y (t0 + (d.val + 1)) with
          | none => rw [hq] at hσ; exact absurd hσ (by simp [pinSt])
          | some l =>
            exact hl.pin_not_resolve y hy d.val d.isLt (by rw [hq]; rfl) hrs
  · intro d h hs
    have hs' : h.2 = St.c := hs
    rw [hcm d h hs']
    simp [compRow]
  · intro d h hs
    have hs' : h.2 = St.c := hs
    rw [hcm d h hs']
    cases hp : pat d <;> simp [compRow, hp]
  · intro d h hs
    have hs' : h.2 = St.c := hs
    refine ⟨?_, ?_, ?_, ?_, fun e => ⟨?_, ?_⟩⟩ <;> rw [hcm d h hs'] <;>
      cases hp : pat d <;> simp [compRow, hp]
  · intro d h hs σ b hne
    rcases hs with hs | ⟨e, he⟩
    · have hx' : h.2 = St.x := hs
      have hne' : ¬ (σ = St.x ∧ b = false) := by
        intro hh; apply hne; rw [hs]; exact hh
      exact hxr d h hx' σ b hne'
    · have he' : h.2 = St.p e := he
      have hne' : ¬ (σ = St.p e ∧ b = false) := by
        intro hh; apply hne; rw [he]; exact hh
      exact hpr d h e he' σ b hne'

#print axioms bBounds
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
