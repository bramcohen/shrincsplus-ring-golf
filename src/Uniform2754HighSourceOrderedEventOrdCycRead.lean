import Uniform2754HighSourceOrderedEventOrdRunGas6
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
/-!
A slice of the chain cycle read as a Bool list, and the bridge to the cyclic list gas (danieljperry-c1).  DRAFT, checked
standalone against the texts of OrdRunGas2, 5, 6 (not built in the chain).  No `sorry`.  Additive, new names.
No blanket Mathlib import.  Pure: chain values `ZMod 2049` only, no `Site`.

* `win c m`                : the window `c, c + 1, .., c + m - 1`; `win_succ`, `not_mem_win_succ`, `win_full`, `mem_win_2048`,
                             `pred_not_mem_win` (`c - 1 ∉ win c 2048`), `last_eq` (`c + 2048 = c - 1`).
* `rd P c m`               : the configuration of `P` on the window, as a Bool list; `ofFn_eq_rd`, `rd_succ_append`, `rd_all_iff`.
* `lprod_rd`               : the activity product of the reading is the product over `P ∩ win`.
* `wstarts`, `lstarts_rd`  : the run count of the reading, with the boundary at `c` decided by the state.
* `ladm_rd`                : a sufficient condition for the admissibility of the reading.
* `cstarts P`              : the starts of the runs of `P` (`startsOf` of OrdRunsOfDef, restated here to stay independent).
* `weight_le_cycWt`        : THE POINTWISE BRIDGE: for `P ≠ univ` whose runs all have length at least two,
                             `u ^ (cstarts P).card * ∏ v ∈ P, act v ≤ cycWt u (act ∘ (c + ·)) 2048 (rd P c 2048) [c - 1 ∈ P]`
                             for every cut `c` (it is in fact an equality; the three cases are the three branches of `cycWt`).
* `read_inj`, `sum_le_Zcyc`: THE SUM BRIDGE: `∑ P, W P ≤ Zcyc u (act ∘ (c + ·)) 2048` whenever `W` is bounded pointwise by the
                             cyclic configuration weight of the reading.
With `OrdRunGas5.Zcyc_le_cut` this bounds the next-slice gas of the one-date step by the two line gases at the cut `c - 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The chain cycle read as a Bool list -/

/-- The window of `m` chain values `c, c + 1, .., c + m - 1`. -/
def win (c : ZMod 2049) (m : ℕ) : Finset (ZMod 2049) := (Finset.range m).image (fun i : ℕ => c + (i : ZMod 2049))

theorem mem_win {c x : ZMod 2049} {m : ℕ} : x ∈ win c m ↔ ∃ i : ℕ, i < m ∧ c + (i : ZMod 2049) = x := by
  simp [win]

theorem natCast_zmod_eq_zero {i : ℕ} (hi : i < 2049) (h : (i : ZMod 2049) = 0) : i = 0 := by
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi] at this
  simpa using this

theorem natCast_zmod_inj {i j : ℕ} (hi : i < 2049) (hj : j < 2049) (h : (i : ZMod 2049) = (j : ZMod 2049)) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j 2049).1 h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem win_succ (c : ZMod 2049) (m : ℕ) : win c (m + 1) = insert c (win (c + 1) m) := by
  ext x
  rw [Finset.mem_insert, mem_win, mem_win]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | j
    · left; simp
    · right
      exact ⟨j, by omega, by push_cast; ring⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨j + 1, by omega, by push_cast; ring⟩

theorem not_mem_win_succ (c : ZMod 2049) {m : ℕ} (hm : m ≤ 2048) : c ∉ win (c + 1) m := by
  rw [mem_win]
  rintro ⟨i, hi, h⟩
  have h2 : ((i + 1 : ℕ) : ZMod 2049) = 0 := by
    push_cast
    linear_combination h
  have := natCast_zmod_eq_zero (by omega) h2
  omega

theorem succ_mem_win {c x : ZMod 2049} {m : ℕ} (h : x ∈ win c m) : x + 1 ∈ win c (m + 1) := by
  rw [mem_win] at h ⊢
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i + 1, by omega, by push_cast; ring⟩

theorem win_full (c : ZMod 2049) : win c 2049 = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [win, Finset.card_image_of_injOn, Finset.card_range]
  · simp
  · intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact natCast_zmod_inj hi hj (add_left_cancel h)

theorem last_eq (c : ZMod 2049) : c + (2048 : ℕ) = c - 1 := by
  have : (2049 : ZMod 2049) = 0 := by
    have := ZMod.natCast_self 2049
    exact_mod_cast this
  linear_combination this

theorem pred_not_mem_win (c : ZMod 2049) : c - 1 ∉ win c 2048 := by
  rw [mem_win]
  rintro ⟨i, hi, h⟩
  rw [← last_eq] at h
  have := natCast_zmod_inj (by omega) (by omega) (add_left_cancel h)
  omega

theorem mem_win_2048 {c x : ZMod 2049} (hx : x ≠ c - 1) : x ∈ win c 2048 := by
  have h1 : x ∈ win c 2049 := by rw [win_full]; exact Finset.mem_univ x
  rw [mem_win] at h1 ⊢
  obtain ⟨i, hi, rfl⟩ := h1
  refine ⟨i, ?_, rfl⟩
  by_contra hc
  have : i = 2048 := by omega
  subst this
  exact hx (last_eq c)

/-- The configuration of `P` on the `m` chain values from `c`. -/
def rd (P : Finset (ZMod 2049)) : ZMod 2049 → ℕ → List Bool
  | _, 0 => []
  | c, m + 1 => decide (c ∈ P) :: rd P (c + 1) m

theorem rd_length (P : Finset (ZMod 2049)) : ∀ (m : ℕ) (c : ZMod 2049), (rd P c m).length = m := by
  intro m
  induction m with
  | zero => intro c; simp [rd]
  | succ m ih => intro c; simp [rd, ih]

theorem rd_succ_append (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049), rd P c (m + 1) = rd P c m ++ [decide (c + (m : ZMod 2049) ∈ P)] := by
  intro m
  induction m with
  | zero => intro c; simp [rd]
  | succ m ih =>
    intro c
    rw [rd, ih (c + 1), rd]
    simp only [List.cons_append, List.cons.injEq, true_and]
    congr 2
    push_cast
    ring

theorem ofFn_eq_rd (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049), List.ofFn (fun i : Fin m => decide (c + ((i : ℕ) : ZMod 2049) ∈ P)) = rd P c m := by
  intro m
  induction m with
  | zero => intro c; simp [rd]
  | succ m ih =>
    intro c
    rw [List.ofFn_succ, rd, ← ih (c + 1)]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, List.cons.injEq, true_and]
    congr 1
    funext i
    congr 2
    ring

/-- The activity product of the reading is the product over the occupied window. -/
theorem lprod_rd (act : ZMod 2049 → ℚ) (P : Finset (ZMod 2049)) (c0 : ZMod 2049) :
    ∀ (m j : ℕ), j + m ≤ 2049 →
      lprod (fun k => act (c0 + (k : ZMod 2049))) j (rd P (c0 + (j : ZMod 2049)) m) =
        ∏ v ∈ P ∩ win (c0 + (j : ZMod 2049)) m, act v := by
  intro m
  induction m with
  | zero => intro j _; simp [rd, lprod, win]
  | succ m ih =>
    intro j hj
    have h := ih (j + 1) (by omega)
    have e : c0 + ((j + 1 : ℕ) : ZMod 2049) = c0 + (j : ZMod 2049) + 1 := by push_cast; ring
    rw [e] at h
    rw [rd, lprod, h, win_succ]
    have hn : c0 + (j : ZMod 2049) ∉ P ∩ win (c0 + (j : ZMod 2049) + 1) m := fun hx =>
      not_mem_win_succ _ (by omega) (Finset.mem_of_mem_inter_right hx)
    by_cases hc : c0 + (j : ZMod 2049) ∈ P
    · rw [Finset.inter_insert_of_mem hc, Finset.prod_insert hn]
      simp [hc]
    · rw [Finset.inter_insert_of_notMem hc]
      simp [hc]

#print axioms lprod_rd

theorem St.nxt_ne_E (s : St) : s.nxt ≠ St.E := by cases s <;> simp [St.nxt]

/-- The runs of `P` that start inside the window, the boundary at `c` decided by the state `s`. -/
def wstarts (P : Finset (ZMod 2049)) (c : ZMod 2049) (m : ℕ) (s : St) : ℕ :=
  ((win c m).filter (fun v => v ∈ P ∧ (if v = c then s = St.E else v - 1 ∉ P))).card

theorem lstarts_rd (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049) (s : St), m ≤ 2049 → lstarts s (rd P c m) = wstarts P c m s := by
  intro m
  induction m with
  | zero => intro c s _; simp [rd, lstarts, wstarts, win]
  | succ m ih =>
    intro c s hm
    have hcw : c ∉ win (c + 1) m := not_mem_win_succ c (by omega)
    have hne : ∀ v ∈ win (c + 1) m, v ≠ c := fun v hv h => hcw (h ▸ hv)
    by_cases hc : c ∈ P
    · have hfe : (win (c + 1) m).filter (fun v => v ∈ P ∧ (if v = c then s = St.E else v - 1 ∉ P)) =
          (win (c + 1) m).filter (fun v => v ∈ P ∧ (if v = c + 1 then s.nxt = St.E else v - 1 ∉ P)) := by
        apply Finset.filter_congr
        intro v hv
        have h1 : v ≠ c := hne v hv
        simp only [h1, ↓reduceIte]
        by_cases h2 : v = c + 1
        · subst h2
          simp [hc, St.nxt_ne_E]
        · simp [h2]
      rw [rd, decide_eq_true hc, lstarts, ih (c + 1) s.nxt (by omega)]
      unfold wstarts
      rw [win_succ, Finset.filter_insert, hfe]
      simp only [hc, true_and, ↓reduceIte]
      by_cases hs : s = St.E
      · simp only [hs, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hcw (Finset.mem_of_mem_filter _ h))]
        omega
      · simp [hs]
    · have hfe : (win (c + 1) m).filter (fun v => v ∈ P ∧ (if v = c then s = St.E else v - 1 ∉ P)) =
          (win (c + 1) m).filter (fun v => v ∈ P ∧ (if v = c + 1 then St.E = St.E else v - 1 ∉ P)) := by
        apply Finset.filter_congr
        intro v hv
        have h1 : v ≠ c := hne v hv
        simp only [h1, ↓reduceIte]
        by_cases h2 : v = c + 1
        · subst h2
          simp [hc]
        · simp [h2]
      rw [rd, decide_eq_false hc, lstarts, ih (c + 1) St.E (by omega)]
      unfold wstarts
      rw [win_succ, Finset.filter_insert, hfe]
      simp [hc]

/-- A sufficient condition for the admissibility of the reading: the previous site is occupied iff `s ≠ E`, a state
`O1` forces the first site, and every occupied value of the window has an occupied neighbour inside the window (the value
after the window counts as empty). -/
theorem ladm_rd (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049) (s : St), m ≤ 2049 → (s = St.O1 → 1 ≤ m ∧ c ∈ P) →
      (∀ v ∈ win c m, v ∈ P → (v = c ∧ s ≠ St.E) ∨ (v ≠ c ∧ v - 1 ∈ P) ∨
        (v + 1 ≠ c ∧ v + 1 ∈ win c m ∧ v + 1 ∈ P)) →
      ladm s (rd P c m) := by
  intro m
  induction m with
  | zero =>
    intro c s _ h1 _
    simp only [rd, ladm]
    intro hs
    have := (h1 hs).1
    omega
  | succ m ih =>
    intro c s hm h1 h2
    have hcw : c ∉ win (c + 1) m := not_mem_win_succ c (by omega)
    have hne : ∀ v ∈ win (c + 1) m, v ≠ c := fun v hv h => hcw (h ▸ hv)
    by_cases hc : c ∈ P
    · simp only [rd, hc, decide_true, ladm]
      apply ih (c + 1) s.nxt (by omega)
      · intro hs
        have hsE : s = St.E := by cases s <;> simp_all [St.nxt]
        rcases h2 c (by rw [win_succ]; exact Finset.mem_insert_self _ _) hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h3, h4⟩
        · exact absurd hsE h
        · exact absurd rfl h
        · rw [win_succ, Finset.mem_insert] at h3
          rcases h3 with h3 | h3
          · exfalso
            have h0 : (1 : ZMod 2049) = 0 := by linear_combination h3
            exact absurd h0 (by decide)
          · refine ⟨?_, h4⟩
            rcases m with _ | m
            · simp [win] at h3
            · omega
      · intro v hv hvP
        have hvc : v ≠ c := hne v hv
        rcases h2 v (by rw [win_succ]; exact Finset.mem_insert_of_mem hv) hvP with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h3, h4, h5⟩
        · exact absurd h hvc
        · by_cases hv1 : v = c + 1
          · left; exact ⟨hv1, St.nxt_ne_E s⟩
          · right; left; exact ⟨hv1, h⟩
        · right; right
          refine ⟨?_, ?_, h5⟩
          · intro h; exact hvc (add_right_cancel h)
          · rw [win_succ, Finset.mem_insert] at h4
            rcases h4 with h4 | h4
            · exact absurd h4 h3
            · exact h4
    · simp only [rd, hc, decide_false, ladm]
      refine ⟨fun hs => hc (h1 hs).2, ?_⟩
      apply ih (c + 1) St.E (by omega) (fun h => by cases h)
      intro v hv hvP
      have hvc : v ≠ c := hne v hv
      rcases h2 v (by rw [win_succ]; exact Finset.mem_insert_of_mem hv) hvP with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h3, h4, h5⟩
      · exact absurd h hvc
      · right; left
        refine ⟨?_, h⟩
        intro hv1
        rw [hv1] at h
        simp at h
        exact hc h
      · right; right
        refine ⟨?_, ?_, h5⟩
        · intro h; exact hvc (add_right_cancel h)
        · rw [win_succ, Finset.mem_insert] at h4
          rcases h4 with h4 | h4
          · exact absurd h4 h3
          · exact h4

#print axioms lstarts_rd
#print axioms ladm_rd

theorem cycWt_nonneg {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m : ℕ) (l : List Bool) (b : Bool) :
    0 ≤ cycWt u a m l b := by
  have ha' : ∀ i, 0 ≤ Function.update a m 1 i := by
    intro i
    by_cases h : i = m
    · subst h; simp
    · simp [Function.update_of_ne h, ha i]
  cases b
  · exact lineWt_nonneg hu ha l 0 St.E
  · simp only [cycWt]
    refine mul_nonneg (ha m) ?_
    split_ifs
    · exact mul_nonneg hu (lineWt_nonneg hu ha' _ 0 St.O2)
    · exact mul_nonneg zero_le_one (lineWt_nonneg hu ha' _ 0 St.O2)
    · exact mul_nonneg hu (lineWt_nonneg hu ha l 0 St.O1)

theorem rd_all_iff (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049), (rd P c m).all id = true ↔ ∀ v ∈ win c m, v ∈ P := by
  intro m
  induction m with
  | zero => intro c; simp [rd, win]
  | succ m ih =>
    intro c
    rw [rd, List.all_cons, Bool.and_eq_true, ih (c + 1), win_succ]
    simp only [id, decide_eq_true_eq, Finset.forall_mem_insert]

theorem rd_getLastD (P : Finset (ZMod 2049)) (c : ZMod 2049) (m : ℕ) :
    (rd P c (m + 1)).getLastD false = decide (c + (m : ZMod 2049) ∈ P) := by
  rw [rd_succ_append]
  simp

theorem pred2_eq (c : ZMod 2049) : c + (2047 : ℕ) = c - 2 := by
  have : (2049 : ZMod 2049) = 0 := by
    have := ZMod.natCast_self 2049
    exact_mod_cast this
  linear_combination this

/-- The starts of the runs of `P` (`startsOf` in OrdRunsOfDef). -/
def cstarts (P : Finset (ZMod 2049)) : Finset (ZMod 2049) := P.filter (fun v => v - 1 ∉ P)

theorem mem_cstarts {P : Finset (ZMod 2049)} {v : ZMod 2049} : v ∈ cstarts P ↔ v ∈ P ∧ v - 1 ∉ P := by
  simp [cstarts]

theorem lprod_rd0 (act : ZMod 2049 → ℚ) (P : Finset (ZMod 2049)) (c : ZMod 2049) {m : ℕ} (hm : m ≤ 2049) :
    lprod (fun k => act (c + (k : ZMod 2049))) 0 (rd P c m) = ∏ v ∈ P ∩ win c m, act v := by
  have := lprod_rd act P c m 0 (by omega)
  simpa using this

/-- THE POINTWISE BRIDGE.  A slice `P` of the chain cycle (not the full cycle) whose runs all have length at least two
weighs, as `u` per run times the activities, at most its cyclic configuration weight read from `c` with the cut at `c - 1`. -/
theorem weight_le_cycWt (u : ℚ) (act : ZMod 2049 → ℚ)
    {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) (hnb : ∀ v ∈ P, v - 1 ∈ P ∨ v + 1 ∈ P) (c : ZMod 2049) :
    u ^ (cstarts P).card * ∏ v ∈ P, act v ≤
      cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (rd P c 2048) (decide (c - 1 ∈ P)) := by
  set A : ℕ → ℚ := fun k => act (c + (k : ZMod 2049)) with hA
  have hA2048 : A 2048 = act (c - 1) := by simp only [hA]; rw [← last_eq]
  have hlast : (rd P c 2048).getLastD false = decide (c - 2 ∈ P) := by
    rw [rd_getLastD, pred2_eq]
  by_cases h1 : c - 1 ∈ P
  · -- the cut is occupied
    have hsub : P ∩ win c 2048 = P.erase (c - 1) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hv, hw⟩
        exact ⟨fun h => pred_not_mem_win c (by rw [← h]; exact hw), hv⟩
      · rintro ⟨hne, hv⟩
        exact ⟨hv, mem_win_2048 hne⟩
    have hprodP : ∏ v ∈ P, act v = act (c - 1) * ∏ v ∈ P.erase (c - 1), act v := (Finset.mul_prod_erase P act h1).symm
    simp only [decide_eq_true h1, cycWt, hlast]
    by_cases h2 : c - 2 ∈ P
    · -- the run through the cut continues to the left: state O2, virtual site
      simp only [decide_eq_true h2, ↓reduceIte]
      have hall : ¬ (rd P c 2048).all id = true := by
        rw [rd_all_iff]
        intro h
        apply hP
        apply Finset.eq_univ_of_forall
        intro v
        by_cases hv : v = c - 1
        · rw [hv]; exact h1
        · exact h v (mem_win_2048 hv)
      simp only [hall, Bool.false_eq_true, ↓reduceIte, one_mul]
      have e1 : rd P c 2048 ++ [true] = rd P c 2049 := by
        rw [rd_succ_append P 2048 c, last_eq, decide_eq_true h1]
      rw [e1]
      set act' : ZMod 2049 → ℚ := Function.update act (c - 1) 1 with hact'
      have hcongr : lineWt u (Function.update A 2048 1) 0 St.O2 (rd P c 2049) =
          lineWt u (fun k => act' (c + (k : ZMod 2049))) 0 St.O2 (rd P c 2049) := by
        apply lineWt_congr
        intro j _ hj
        rw [rd_length] at hj
        by_cases hj2 : j = 2048
        · subst hj2
          simp only [Function.update_self, hact', last_eq]
        · rw [Function.update_of_ne hj2, hA]
          simp only [hact']
          rw [Function.update_of_ne]
          intro h
          rw [← last_eq] at h
          exact hj2 (natCast_zmod_inj (by omega) (by omega) (add_left_cancel h))
      rw [hcongr, lineWt_eq]
      have hadm : ladm St.O2 (rd P c 2049) := by
        apply ladm_rd P 2049 c St.O2 le_rfl (fun h => by cases h)
        intro v _ hv
        rcases hnb v hv with h | h
        · by_cases hvc : v = c
          · left; exact ⟨hvc, by decide⟩
          · right; left; exact ⟨hvc, h⟩
        · by_cases hvc : v = c
          · left; exact ⟨hvc, by decide⟩
          · by_cases hv1 : v = c - 1
            · right; left
              refine ⟨hvc, ?_⟩
              rw [hv1, show c - 1 - 1 = c - 2 by ring]
              exact h2
            · right; right
              refine ⟨?_, by rw [win_full]; exact Finset.mem_univ _, h⟩
              intro hvc1
              exact hv1 (by linear_combination hvc1)
      rw [if_pos hadm, lstarts_rd P 2049 c St.O2 le_rfl, lprod_rd0 act' P c le_rfl, win_full, Finset.inter_univ]
      have hst : wstarts P c 2049 St.O2 = (cstarts P).card := by
        unfold wstarts
        apply congrArg Finset.card
        ext v
        simp only [Finset.mem_filter, win_full, Finset.mem_univ, true_and, mem_cstarts]
        constructor
        · rintro ⟨hv, h⟩
          by_cases hvc : v = c
          · simp [hvc] at h
          · simp only [hvc, ↓reduceIte] at h; exact ⟨hv, h⟩
        · rintro ⟨hv, h⟩
          have hvc : v ≠ c := fun hvc => h (by rw [hvc]; exact h1)
          simp only [hvc, ↓reduceIte]; exact ⟨hv, h⟩
      have hprod' : ∏ v ∈ P, act' v = ∏ v ∈ P.erase (c - 1), act v := by
        rw [← Finset.mul_prod_erase P act' h1]
        simp only [hact', Function.update_self, one_mul]
        apply Finset.prod_congr rfl
        intro v hv
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      rw [hst, hprod', hA2048, hprodP]
      exact le_of_eq (by ring)
    · -- the cut starts its run: state O1, the run costs u
      simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      rw [lineWt_eq]
      have hcP : c ∈ P := by
        rcases hnb (c - 1) h1 with h | h
        · rw [show c - 1 - 1 = c - 2 by ring] at h
          exact absurd h h2
        · rwa [sub_add_cancel] at h
      have hadm : ladm St.O1 (rd P c 2048) := by
        apply ladm_rd P 2048 c St.O1 (by omega) (fun _ => ⟨by omega, hcP⟩)
        intro v hvw hv
        rcases hnb v hv with h | h
        · by_cases hvc : v = c
          · left; exact ⟨hvc, by decide⟩
          · right; left; exact ⟨hvc, h⟩
        · by_cases hvc : v = c
          · left; exact ⟨hvc, by decide⟩
          · right; right
            refine ⟨?_, ?_, h⟩
            · intro hvc1
              have : v = c - 1 := by linear_combination hvc1
              subst this
              exact pred_not_mem_win c hvw
            · apply mem_win_2048
              intro hv1
              have : v = c - 2 := by linear_combination hv1
              subst this
              exact h2 hv
      rw [if_pos hadm, lstarts_rd P 2048 c St.O1 (by omega), lprod_rd0 act P c (by omega), hsub]
      have hmem : c - 1 ∈ cstarts P := by
        rw [mem_cstarts, show c - 1 - 1 = c - 2 by ring]
        exact ⟨h1, h2⟩
      have hst : wstarts P c 2048 St.O1 = (cstarts P).card - 1 := by
        unfold wstarts
        rw [← Finset.card_erase_of_mem hmem]
        apply congrArg Finset.card
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, mem_cstarts]
        constructor
        · rintro ⟨hvw, hv, h⟩
          by_cases hvc : v = c
          · simp [hvc] at h
          · simp only [hvc, ↓reduceIte] at h
            exact ⟨fun hv1 => pred_not_mem_win c (by rw [← hv1]; exact hvw), hv, h⟩
        · rintro ⟨hv1, hv, h⟩
          have hvc : v ≠ c := fun hvc => h (by rw [hvc]; exact h1)
          refine ⟨mem_win_2048 hv1, hv, ?_⟩
          simp only [hvc, ↓reduceIte]; exact h
      have hpos : 1 ≤ (cstarts P).card := Finset.card_pos.2 ⟨c - 1, hmem⟩
      rw [hst, hA2048, hprodP]
      have e : u ^ (cstarts P).card = u * u ^ ((cstarts P).card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [e]
      exact le_of_eq (by ring)
  · -- the cut is empty: state E on the 2048 sites
    simp only [decide_eq_false h1, cycWt]
    rw [lineWt_eq]
    have hadm : ladm St.E (rd P c 2048) := by
      apply ladm_rd P 2048 c St.E (by omega) (fun h => by cases h)
      intro v hvw hv
      rcases hnb v hv with h | h
      · right; left
        refine ⟨?_, h⟩
        intro hvc
        subst hvc
        exact h1 h
      · right; right
        refine ⟨?_, ?_, h⟩
        · intro hvc1
          have : v = c - 1 := by linear_combination hvc1
          subst this
          exact h1 hv
        · apply mem_win_2048
          intro hv1
          rw [hv1] at h
          exact h1 h
    rw [if_pos hadm, lstarts_rd P 2048 c St.E (by omega), lprod_rd0 act P c (by omega)]
    have hsub : P ∩ win c 2048 = P := by
      apply Finset.inter_eq_left.2
      intro v hv
      exact mem_win_2048 (fun h => h1 (by rw [← h]; exact hv))
    have hst : wstarts P c 2048 St.E = (cstarts P).card := by
      unfold wstarts
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter, mem_cstarts]
      constructor
      · rintro ⟨_, hv, h⟩
        by_cases hvc : v = c
        · exact ⟨hv, by rw [hvc]; exact h1⟩
        · simp only [hvc, ↓reduceIte] at h; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩
        refine ⟨mem_win_2048 (fun hv1 => h1 (by rw [← hv1]; exact hv)), hv, ?_⟩
        by_cases hvc : v = c
        · simp [hvc]
        · simp only [hvc, ↓reduceIte]; exact h
    rw [hst, hsub]

#print axioms weight_le_cycWt

/-- The reading map `P ↦ (configuration on the 2048 values from c, cut bit)` is injective. -/
theorem read_inj (c : ZMod 2049) : Function.Injective (fun P : Finset (ZMod 2049) =>
    ((fun i : Fin 2048 => decide (c + ((i : ℕ) : ZMod 2049) ∈ P)), decide (c - 1 ∈ P))) := by
  intro P Q h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext v
  by_cases hv : v = c - 1
  · subst hv
    simpa using h2
  · obtain ⟨i, hi, rfl⟩ := mem_win.1 (mem_win_2048 hv)
    have := congrFun h1 ⟨i, hi⟩
    simpa using this

/-- THE SUM BRIDGE.  Any weight bounded pointwise by the cyclic configuration weight of the reading sums to at most
`Zcyc` read from `c`, the cut at `c - 1`. -/
theorem sum_le_Zcyc {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (W : Finset (ZMod 2049) → ℚ)
    (hW : ∀ P, W P ≤ cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (rd P c 2048) (decide (c - 1 ∈ P))) :
    ∑ P : Finset (ZMod 2049), W P ≤ Zcyc u (fun k => act (c + (k : ZMod 2049))) 2048 := by
  set A : ℕ → ℚ := fun k => act (c + (k : ZMod 2049)) with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => hact _
  set F : (Fin 2048 → Bool) × Bool → ℚ := fun q => cycWt u A 2048 (List.ofFn q.1) q.2 with hF
  have hZ : Zcyc u A 2048 = ∑ q : (Fin 2048 → Bool) × Bool, F q := by
    rw [Fintype.sum_prod_type]
    unfold Zcyc
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_bool]
    simp only [hF]
    ring
  rw [hZ]
  set φ : Finset (ZMod 2049) → (Fin 2048 → Bool) × Bool := fun P =>
    ((fun i : Fin 2048 => decide (c + ((i : ℕ) : ZMod 2049) ∈ P)), decide (c - 1 ∈ P)) with hφ
  have hWF : ∀ P, W P ≤ F (φ P) := by
    intro P
    have := hW P
    simp only [hF, hφ]
    rwa [ofFn_eq_rd P 2048 c]
  calc ∑ P : Finset (ZMod 2049), W P ≤ ∑ P : Finset (ZMod 2049), F (φ P) := Finset.sum_le_sum fun P _ => hWF P
    _ = ∑ q ∈ Finset.univ.image φ, F q := by
        rw [Finset.sum_image]
        intro P _ Q _ h
        exact read_inj c h
    _ ≤ ∑ q : (Fin 2048 → Bool) × Bool, F q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro q _ _
        exact cycWt_nonneg hu hA0 2048 _ _

#print axioms sum_le_Zcyc
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
