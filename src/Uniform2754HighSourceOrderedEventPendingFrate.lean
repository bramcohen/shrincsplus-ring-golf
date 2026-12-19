import Uniform2754HighSourceOrderedEventBCorollaries
import Uniform2754HighSourceOrderedEventWideZero
/-!
The pending helper with the model's rate (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `bBounds_off` : `bBounds` with the two background events restricted to a helper that is off the site at the day (`resolves d and not onS d`, `onS (d + 1) and not onS d`): the history of a `b` helper has `stB = b`, i.e. not on the site, so the same rows follow.
* `bad_le` : the bad-day bound of `bBounds_alias` as a stand-alone lemma (same proof).
* `pendingBounds_frate` : `pendingBounds` with the `alpha`, `beta` rows `2 frate (width k, t) / (1 - eps)`: for `width k * 2^t <= 1024` the off-site event is empty (`wide_zero_res/arr`), otherwise `rateWide = frate`.  The bad events and the pin row keep `rateWide`.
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

theorem frate_nonneg (u t : ℕ) : 0 ≤ frate u t := by
  unfold frate
  split_ifs
  · exact le_refl _
  · positivity

theorem bBounds_off {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (ρres ρarr : Fin 4 → ℚ) (ρpin : Fin 4 → Fin 4 → ℚ) (η : ℕ → ℚ)
    (hρres : ∀ d, 0 ≤ ρres d) (hρarr : ∀ d, 0 ≤ ρarr d) (hρpin : ∀ d e, 0 ≤ ρpin d e)
    (hres : ∀ d : Fin 4, probability (fun y => Hi y ∧ (resolves k x y (t0 + d.val) ∧ ¬ onS k x y (t0 + d.val))) ≤
      probability Hi * ρres d)
    (harr : ∀ d : Fin 4, probability (fun y => Hi y ∧ (onS k x y (t0 + (d.val + 1)) ∧ ¬ onS k x y (t0 + d.val))) ≤
      probability Hi * ρarr d)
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
        (fun y => resolves k x y (t0 + d.val) ∧ ¬ onS k x y (t0 + d.val)) (ρres d) (hρres d) (hres d) ?_) (hα d)
      intro y hy hh hσ hb'
      rw [hbit'] at hb'
      have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
      exact ⟨of_decide_eq_true hb', ((stB_b_iff k x t0 PS y d.val).mp hsy).1⟩
  · intro d h hs
    have hb : h.2 = St.b := hs
    rcases hbcls d h hb with h1 | ⟨h0, hM⟩
    · rw [h1 St.c false (by simp)]; exact hnb d
    · refine le_trans (b_row_le k x t0 PS hl η hbad heps pat d h hb h0 hM St.c false
        (fun y => onS k x y (t0 + (d.val + 1)) ∧ ¬ onS k x y (t0 + d.val)) (ρarr d) (hρarr d) (harr d) ?_) (hβ d)
      intro y hy hh hσ hb'
      have hsy : stB k x t0 PS y d.val = St.b := (congrArg Prod.snd hh).trans hb
      exact ⟨(stB_c_iff k x t0 PS y (d.val + 1)).mp hσ, ((stB_b_iff k x t0 PS y d.val).mp hsy).1⟩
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

/-- The bad-day bound of `bBounds_alias`, as a stand-alone lemma. -/
theorem bad_le {Hi : Ticket → Prop} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hal : ∀ t, t0 ≤ t → t ≤ t0 + 4 → ∀ S : Finset Site,
      probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) ≤ probability Hi * (S.card * r t))
    (Sres Sarr : Fin 4 → Finset Site) (hSres : ∀ d, (Sres d).card ≤ 2) (hSarr : ∀ d, (Sarr d).card ≤ 2)
    (hresS : ∀ y, Hi y → ∀ d : Fin 4, resolves k x y (t0 + d.val) → (Event.path k y).site (t0 + d.val) ∈ Sres d)
    (harrS : ∀ y, Hi y → ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) → (Event.path k y).site (t0 + d.val) ∈ Sarr d)
    (N : ℕ → ℚ) (hN : ∀ j : ℕ, j < 4 →
      ((Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))).card : ℚ) ≤ N j) :
    ∀ j, j < 4 → probability (fun y => Hi y ∧ badE k x t0 PS y j) ≤ probability Hi * etaOf t0 N r j := by
  have hP0 : 0 ≤ probability Hi := probNN _
  intro j hj
  let d : Fin 4 := ⟨j, hj⟩
  let U : Finset Site := Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))
  have h1 := hal (t0 + j) (by omega) (by omega) (Sres d ∪ Sarr d)
  have h2 := hal (t0 + (j + 1)) (by omega) (by omega) U
  have hc1 : (((Sres d ∪ Sarr d).card : ℕ) : ℚ) ≤ 4 := by
    have : (Sres d ∪ Sarr d).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by have := hSres d; have := hSarr d; omega)
    exact_mod_cast this
  have hc2 : (U.card : ℚ) ≤ N j := hN j hj
  have hbad1 := prob_or_le (fun y => Hi y ∧ badE k x t0 PS y j)
    (fun y => Hi y ∧ (Event.path k y).site (t0 + j) ∈ Sres d ∪ Sarr d)
    (fun y => Hi y ∧ (Event.path k y).site (t0 + (j + 1)) ∈ U) (by
      rintro y ⟨hy, hb⟩
      rcases hb with h | h | h
      · exact Or.inl ⟨hy, Finset.mem_union_left _ (hresS y hy d h)⟩
      · exact Or.inl ⟨hy, Finset.mem_union_right _ (harrS y hy d h)⟩
      · right
        refine ⟨hy, ?_⟩
        cases hq : pinAt k PS y (t0 + (j + 1)) with
        | none => rw [hq] at h; exact absurd h (by simp)
        | some l =>
          exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, pinAt_some k PS hq⟩)
  have hr1 := hr (t0 + j)
  have hr2 := hr (t0 + (j + 1))
  have e1 : probability Hi * (((Sres d ∪ Sarr d).card : ℚ) * r (t0 + j)) ≤ probability Hi * (4 * r (t0 + j)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hr1) hP0
  have e2 : probability Hi * ((U.card : ℚ) * r (t0 + (j + 1))) ≤
      probability Hi * (N j * r (t0 + (j + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hr2) hP0
  unfold etaOf
  calc probability (fun y => Hi y ∧ badE k x t0 PS y j)
      ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + j) ∈ Sres d ∪ Sarr d) +
        probability (fun y => Hi y ∧ (Event.path k y).site (t0 + (j + 1)) ∈ U) := hbad1
    _ ≤ probability Hi * (4 * r (t0 + j)) +
        probability Hi * (N j * r (t0 + (j + 1))) :=
      add_le_add (h1.trans e1) (h2.trans e2)
    _ = probability Hi * (4 * r (t0 + j) +
        N j * r (t0 + (j + 1))) := by ring


/-- **Pending helper, model rate.** -/
theorem pendingBounds_frate {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (hind : ∀ (t : ℕ) (S : Finset Site), probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) ≤
      probability Hi * probability (fun y => (Event.path k y).site t ∈ S))
    (Sres Sarr : Fin 4 → Finset Site) (hSres : ∀ d, (Sres d).card ≤ 2) (hSarr : ∀ d, (Sarr d).card ≤ 2)
    (hresS : ∀ y, Hi y → ∀ d : Fin 4, resolves k x y (t0 + d.val) → (Event.path k y).site (t0 + d.val) ∈ Sres d)
    (harrS : ∀ y, Hi y → ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) → (Event.path k y).site (t0 + d.val) ∈ Sarr d)
    (N : ℕ → ℚ) (hN : ∀ j : ℕ, j < 4 →
      ((Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))).card : ℚ) ≤ N j)
    (heps : ∀ d : Fin 4, epsB (etaOf t0 N (rateWide k)) d < 1)
    (hα : ∀ d : Fin 4, 2 * frate (Event.width k) (t0 + d.val) / (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.alpha d)
    (hβ : ∀ d : Fin 4, 2 * frate (Event.width k) (t0 + d.val) / (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.beta d)
    (hπ : ∀ d e : Fin 4, ((PS e (t0 + (d.val + 1))).card : ℚ) * rateWide k (t0 + (d.val + 1)) /
      (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.pin d e) :
    TrueStepBounds (bData k x t0 PS Hi pat).step Rw pat := by
  have hP0 : 0 ≤ probability Hi := probNN _
  have hrnn : ∀ t, 0 ≤ rateWide k t := fun t => by
    unfold rateWide
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hal : ∀ t, t0 ≤ t → t ≤ t0 + 4 → ∀ S : Finset Site,
      probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) ≤ probability Hi * (S.card * rateWide k t) :=
    fun t h1 h2 S => (hind t S).trans
      (mul_le_mul_of_nonneg_left (aliasWide k (by omega) S) (probNN _))
  have hbad := bad_le k x t0 PS (rateWide k) hrnn hal Sres Sarr hSres hSarr hresS harrS N hN
  refine bBounds_off k x t0 PS hexp ht pat Rw hR hl hwin
    (fun d => 2 * frate (Event.width k) (t0 + d.val)) (fun d => 2 * frate (Event.width k) (t0 + d.val))
    (fun d e => ((PS e (t0 + (d.val + 1))).card : ℚ) * rateWide k (t0 + (d.val + 1)))
    (etaOf t0 N (rateWide k))
    (fun d => by have := frate_nonneg (Event.width k) (t0 + d.val); linarith)
    (fun d => by have := frate_nonneg (Event.width k) (t0 + d.val); linarith)
    (fun d e => mul_nonneg (Nat.cast_nonneg _) (hrnn _)) ?_ ?_ ?_ hbad heps hα hβ hπ
  · intro d
    by_cases hs : Event.width k * 2 ^ (t0 + d.val) ≤ 1024
    · have hz : probability (fun y => Hi y ∧ (resolves k x y (t0 + d.val) ∧ ¬ onS k x y (t0 + d.val))) = 0 :=
        prob_zero _ fun y hy => wide_zero_res k x (t0 + d.val) hs y hy.2.2 hy.2.1
      have hf : frate (Event.width k) (t0 + d.val) = 0 := by
        unfold frate; rw [if_pos hs]
      rw [hz, hf]; simp
    · have hs' : 1024 < Event.width k * 2 ^ (t0 + d.val) := not_le.mp hs
      have h1 := hal (t0 + d.val) (by omega) (by have := d.isLt; omega) (Sres d)
      calc probability (fun y => Hi y ∧ (resolves k x y (t0 + d.val) ∧ ¬ onS k x y (t0 + d.val)))
          ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + d.val) ∈ Sres d) :=
            probMono fun y hy => ⟨hy.1, hresS y hy.1 d hy.2.1⟩
        _ ≤ probability Hi * ((Sres d).card * rateWide k (t0 + d.val)) := h1
        _ ≤ probability Hi * (2 * frate (Event.width k) (t0 + d.val)) := by
            rw [← rateWide_eq_frate k _ hs']
            refine mul_le_mul_of_nonneg_left ?_ hP0
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSres d) (hrnn _)
  · intro d
    by_cases hs : Event.width k * 2 ^ (t0 + d.val) ≤ 1024
    · have hz : probability (fun y => Hi y ∧ (onS k x y (t0 + (d.val + 1)) ∧ ¬ onS k x y (t0 + d.val))) = 0 :=
        prob_zero _ fun y hy => wide_zero_arr k x (t0 + d.val) hs y hy.2.2 hy.2.1
      have hf : frate (Event.width k) (t0 + d.val) = 0 := by
        unfold frate; rw [if_pos hs]
      rw [hz, hf]; simp
    · have hs' : 1024 < Event.width k * 2 ^ (t0 + d.val) := not_le.mp hs
      have h1 := hal (t0 + d.val) (by omega) (by have := d.isLt; omega) (Sarr d)
      calc probability (fun y => Hi y ∧ (onS k x y (t0 + (d.val + 1)) ∧ ¬ onS k x y (t0 + d.val)))
          ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + d.val) ∈ Sarr d) :=
            probMono fun y hy => ⟨hy.1, harrS y hy.1 d hy.2.1⟩
        _ ≤ probability Hi * ((Sarr d).card * rateWide k (t0 + d.val)) := h1
        _ ≤ probability Hi * (2 * frate (Event.width k) (t0 + d.val)) := by
            rw [← rateWide_eq_frate k _ hs']
            refine mul_le_mul_of_nonneg_left ?_ hP0
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSarr d) (hrnn _)
  · intro d e
    exact hal (t0 + (d.val + 1)) (by omega) (by have := d.isLt; omega) (PS e (t0 + (d.val + 1)))

#print axioms bBounds_off
#print axioms bad_le
#print axioms pendingBounds_frate
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
