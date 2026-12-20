import Uniform2754HighSourceOrderedEventOrdCycRead
/-!
The converse reading: from configurations back to slices, for the lower bound side (danieljperry-c1).  DRAFT, checked
standalone against the texts of OrdRunGas2, 5, 6 and OrdCycRead (not built in the chain).  No `sorry`.  Additive, new names.
Pure: chain values `ZMod 2049` only.

* `nb_of_ladm_rd`   : the converse of `ladm_rd`: an admissible reading satisfies the neighbour condition inside the window.
* `weight_eq_cycWt` : the pointwise bridge of OrdCycRead as an equality (same proof, `=` in place of `≤`).
* `cfgSet c g`      : the slice of a configuration `g` on the 2048 values from `c`; `rd_cfgSet` (reading it back gives `g`),
                      `pred_not_mem_cfgSet`, `cfgSet_ne_univ`, `cfgSet_inj`.
* `cycWt_false_eq`  : the cyclic configuration weight of `(g, cut empty)` equals the slice weight of `cfgSet c g` when the
                      neighbour condition holds, and is `0` otherwise.
So the cut-empty part of `Zcyc`, which is `E (Z3 u a 2048 0)` by `Z3st_eq_sum`, is a sum of slice weights over distinct
admissible slices: the lower bound `Gam_t ≥ E (Z3 ..)` of the one-date step.
Note for proofs: `List.ofFn g` with `g : Fin 2048 → Bool` must be kept opaque (`generalize`), its weak head normal form is
2048 unfoldings deep.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The converse reading: from configurations back to slices (lower bound side) -/

/-- The converse of `ladm_rd`: an admissible reading satisfies the neighbour condition inside the window. -/
theorem nb_of_ladm_rd (P : Finset (ZMod 2049)) :
    ∀ (m : ℕ) (c : ZMod 2049) (s : St), m ≤ 2049 → ladm s (rd P c m) →
      ∀ v ∈ win c m, v ∈ P → (v = c ∧ s ≠ St.E) ∨ (v ≠ c ∧ v - 1 ∈ P) ∨
        (v + 1 ≠ c ∧ v + 1 ∈ win c m ∧ v + 1 ∈ P) := by
  intro m
  induction m with
  | zero => intro c s _ _ v hv; simp [win] at hv
  | succ m ih =>
    intro c s hm hadm v hv hvP
    have hcw : c ∉ win (c + 1) m := not_mem_win_succ c (by omega)
    rw [win_succ, Finset.mem_insert] at hv
    by_cases hc : c ∈ P
    · simp only [rd, decide_eq_true hc, ladm] at hadm
      rcases hv with hvc | hv
      · -- v is c itself
        by_cases hs : s = St.E
        · -- the run starts at c: it must go on at c + 1
          rw [hs] at hadm
          simp only [St.nxt] at hadm
          right; right
          rw [hvc]
          refine ⟨?_, ?_, ?_⟩
          · intro h
            have h0 : (1 : ZMod 2049) = 0 := by linear_combination h
            exact absurd h0 (by decide)
          · rw [win_succ]
            rcases m with _ | m
            · simp only [rd, ladm] at hadm
              exact absurd rfl hadm
            · exact Finset.mem_insert_of_mem (by rw [win_succ]; exact Finset.mem_insert_self _ _)
          · rcases m with _ | m
            · simp only [rd, ladm] at hadm
              exact absurd rfl hadm
            · by_contra hc1
              simp only [rd, decide_eq_false hc1, ladm] at hadm
              exact hadm.1 rfl
        · left; exact ⟨hvc, hs⟩
      · have hvc : v ≠ c := fun h => hcw (h ▸ hv)
        rcases ih (c + 1) s.nxt (by omega) hadm v hv hvP with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, h4, h5⟩
        · right; left; exact ⟨hvc, by rw [h1, add_sub_cancel_right]; exact hc⟩
        · right; left; exact ⟨hvc, h2⟩
        · right; right
          refine ⟨?_, ?_, h5⟩
          · intro h
            rw [h] at h4
            exact hcw h4
          · rw [win_succ]; exact Finset.mem_insert_of_mem h4
    · simp only [rd, decide_eq_false hc, ladm] at hadm
      rcases hv with hvc | hv
      · exact absurd (hvc ▸ hvP) hc
      · have hvc : v ≠ c := fun h => hcw (h ▸ hv)
        rcases ih (c + 1) St.E (by omega) hadm.2 v hv hvP with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h3, h4, h5⟩
        · exact absurd rfl h1
        · right; left; exact ⟨hvc, h2⟩
        · right; right
          refine ⟨?_, ?_, h5⟩
          · intro h
            rw [h] at h4
            exact hcw h4
          · rw [win_succ]; exact Finset.mem_insert_of_mem h4

/-- THE POINTWISE BRIDGE AS AN EQUALITY (the proof of `weight_le_cycWt` in OrdCycRead, with `=`). -/
theorem weight_eq_cycWt (u : ℚ) (act : ZMod 2049 → ℚ)
    {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) (hnb : ∀ v ∈ P, v - 1 ∈ P ∨ v + 1 ∈ P) (c : ZMod 2049) :
    u ^ (cstarts P).card * ∏ v ∈ P, act v =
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
      ring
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
      ring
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

#print axioms weight_eq_cycWt

/-- The slice of a configuration `g` on the 2048 values from `c` (the cut `c - 1` empty). -/
def cfgSet (c : ZMod 2049) (g : Fin 2048 → Bool) : Finset (ZMod 2049) :=
  (Finset.univ.filter (fun i : Fin 2048 => g i = true)).image (fun i : Fin 2048 => c + ((i : ℕ) : ZMod 2049))

theorem mem_cfgSet {c v : ZMod 2049} {g : Fin 2048 → Bool} :
    v ∈ cfgSet c g ↔ ∃ i : Fin 2048, g i = true ∧ c + ((i : ℕ) : ZMod 2049) = v := by
  simp [cfgSet]

theorem cfgSet_subset_win (c : ZMod 2049) (g : Fin 2048 → Bool) : cfgSet c g ⊆ win c 2048 := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_cfgSet.1 hv
  exact mem_win.2 ⟨i, i.isLt, rfl⟩

theorem pred_not_mem_cfgSet (c : ZMod 2049) (g : Fin 2048 → Bool) : c - 1 ∉ cfgSet c g :=
  fun h => pred_not_mem_win c (cfgSet_subset_win c g h)

theorem cfgSet_ne_univ (c : ZMod 2049) (g : Fin 2048 → Bool) : cfgSet c g ≠ Finset.univ := by
  intro h
  exact pred_not_mem_cfgSet c g (h ▸ Finset.mem_univ _)

theorem mem_cfgSet_iff (c : ZMod 2049) (g : Fin 2048 → Bool) (i : Fin 2048) :
    c + ((i : ℕ) : ZMod 2049) ∈ cfgSet c g ↔ g i = true := by
  rw [mem_cfgSet]
  constructor
  · rintro ⟨j, hj, h⟩
    have := natCast_zmod_inj (by omega) (by omega) (add_left_cancel h)
    rwa [Fin.ext this] at hj
  · intro h
    exact ⟨i, h, rfl⟩

theorem rd_cfgSet (c : ZMod 2049) (g : Fin 2048 → Bool) : rd (cfgSet c g) c 2048 = List.ofFn g := by
  rw [← ofFn_eq_rd]
  apply congrArg List.ofFn
  funext i
  simp [mem_cfgSet_iff]

theorem cfgSet_inj (c : ZMod 2049) : Function.Injective (cfgSet c) := by
  intro g h e
  have := congrArg (fun P => rd P c 2048) e
  simp only [rd_cfgSet] at this
  exact List.ofFn_injective this

/-- The cyclic configuration weight of `(g, cut empty)` is the slice weight of `cfgSet c g` when it is admissible, else `0`. -/
theorem cycWt_false_eq (u : ℚ) (act : ZMod 2049 → ℚ) (c : ZMod 2049) (g : Fin 2048 → Bool) :
    cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (List.ofFn g) false =
      if ∀ v ∈ cfgSet c g, v - 1 ∈ cfgSet c g ∨ v + 1 ∈ cfgSet c g then
        u ^ (cstarts (cfgSet c g)).card * ∏ v ∈ cfgSet c g, act v else 0 := by
  -- `List.ofFn g` must stay opaque: its weak head normal form is 2048 unfoldings deep.
  have hrd : rd (cfgSet c g) c 2048 = List.ofFn g := rd_cfgSet c g
  generalize hl : List.ofFn g = l at hrd ⊢
  split_ifs with hnb
  · have e := weight_eq_cycWt u act (cfgSet_ne_univ c g) hnb c
    rw [hrd, decide_eq_false (pred_not_mem_cfgSet c g)] at e
    exact e.symm
  · change lineWt u (fun k => act (c + (k : ZMod 2049))) 0 St.E l = 0
    rw [lineWt_eq, if_neg]
    intro hadm
    apply hnb
    have key := nb_of_ladm_rd (cfgSet c g) 2048 c St.E (by norm_num)
    rw [hrd] at key
    intro v hv
    have hvw : v ∈ win c 2048 := cfgSet_subset_win c g hv
    rcases key hadm v hvw hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
    · exact absurd rfl h
    · left; exact h
    · right; exact h

#print axioms cycWt_false_eq
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
