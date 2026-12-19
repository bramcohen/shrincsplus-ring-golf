import Uniform2754HighSourceOrderedEventOrdRunsOfDef
/-!
The run lengths of a slice add up to its size (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Piece 2 of 4 for `runsOf` (piece 1: `OrdRunsOfDef`).

* `runLenAux_gt`, `runLen_gt` : if `c, c+1, ..., c+i` are all in `P` (and `i < n`, resp. `i < 2049`) then `i < runLen P c`.
* `exists_start` : every element `x` of `P` (`P` not the full cycle) lies in the run of some start `c`: `c ∈ startsOf P`, `i < runLen P c`, `c + i = x`.
* `run_inj` : distinct (start, offset) pairs with offsets inside their runs give distinct elements: two runs are disjoint and a run is read once.
* `sum_runLen_starts` : `∑ c ∈ startsOf P, runLen P c = P.card` (`P` not the full cycle).
* `runsOfZ_sum` : `(runsOfZ P).sum = P.card`; `runsOf_sum` : for a slice `S` that is not the full cycle with `runsOf S = some l`, `l.sum = S.card`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem runLenAux_gt (P : Finset (ZMod 2049)) : ∀ (n : ℕ) (c : ZMod 2049) (i : ℕ), i < n →
    (∀ j : ℕ, j ≤ i → c + (j : ZMod 2049) ∈ P) → i < runLenAux P c n := by
  intro n
  induction n with
  | zero => intro c i h _; omega
  | succ n ih =>
    intro c i hi h
    unfold runLenAux
    have hc : c ∈ P := by simpa using h 0 (Nat.zero_le _)
    rw [if_pos hc]
    cases i with
    | zero => omega
    | succ j =>
      have h2 : j < runLenAux P (c + 1) n := by
        refine ih (c + 1) j (by omega) (fun j' hj' => ?_)
        have := h (j' + 1) (by omega)
        have e : c + ((j' + 1 : ℕ) : ZMod 2049) = c + 1 + (j' : ZMod 2049) := by push_cast; ring
        rw [e] at this
        exact this
      omega

theorem runLen_gt {P : Finset (ZMod 2049)} {c : ZMod 2049} {i : ℕ} (hi : i < 2049)
    (h : ∀ j : ℕ, j ≤ i → c + (j : ZMod 2049) ∈ P) : i < runLen P c :=
  runLenAux_gt P 2049 c i hi h

theorem exists_start {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) {x : ZMod 2049} (hx : x ∈ P) :
    ∃ c ∈ startsOf P, ∃ i : ℕ, i < runLen P c ∧ c + (i : ZMod 2049) = x := by
  have hex : ∃ j : ℕ, x - (j : ZMod 2049) ∉ P := by
    by_contra hcon
    push_neg at hcon
    apply hP
    refine Finset.eq_univ_of_forall fun y => ?_
    have := hcon (x - y).val
    simpa using this
  set j0 := Nat.find hex with hj0
  have hj0spec : x - (j0 : ZMod 2049) ∉ P := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < j0 → x - (m : ZMod 2049) ∈ P := by
    intro m hm
    have := Nat.find_min hex hm
    simpa using this
  have hj0pos : 1 ≤ j0 := by
    by_contra h0
    have : j0 = 0 := by omega
    rw [this] at hj0spec
    simp at hj0spec
    exact hj0spec hx
  have hj0le : j0 ≤ 2048 := by
    have hy : ∃ y, y ∉ P := by
      by_contra hcon
      push_neg at hcon
      exact hP (Finset.eq_univ_of_forall hcon)
    obtain ⟨y, hy⟩ := hy
    have h1 : j0 ≤ (x - y).val := Nat.find_min' hex (by simpa using hy)
    have h2 := ZMod.val_lt (x - y)
    omega
  obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
  refine ⟨x - (i : ZMod 2049), ?_, i, ?_, by ring⟩
  · rw [mem_startsOf]
    refine ⟨?_, ?_⟩
    · exact hmin i (by omega)
    · have e : x - (i : ZMod 2049) - 1 = x - (j0 : ZMod 2049) := by rw [hi]; push_cast; ring
      rw [e]; exact hj0spec
  · refine runLen_gt (by omega) (fun j hj => ?_)
    have e : x - (i : ZMod 2049) + (j : ZMod 2049) = x - ((i - j : ℕ) : ZMod 2049) := by
      rw [Nat.cast_sub hj]; ring
    rw [e]
    exact hmin (i - j) (by omega)

theorem run_inj_aux {P : Finset (ZMod 2049)} {c c' : ZMod 2049} {i i' : ℕ}
    (hc : c ∈ startsOf P) (hc' : c' ∈ startsOf P) (hi : i < runLen P c)
    (hle : i' ≤ i) (he : c + (i : ZMod 2049) = c' + (i' : ZMod 2049)) : c = c' ∧ i = i' := by
  rcases Nat.eq_zero_or_pos (i - i') with hd | hd
  · have hii : i = i' := by omega
    subst hii
    exact ⟨by simpa using he, rfl⟩
  · exfalso
    have hc'eq : c' = c + ((i - i' : ℕ) : ZMod 2049) := by
      rw [Nat.cast_sub hle]; linear_combination -he
    have hmem : c + (((i - i') - 1 : ℕ) : ZMod 2049) ∈ P := runLen_mem (by omega)
    have e : c' - 1 = c + (((i - i') - 1 : ℕ) : ZMod 2049) := by
      rw [hc'eq]
      have hs : i - i' = (i - i' - 1) + 1 := by omega
      have : ((i - i' : ℕ) : ZMod 2049) = (((i - i') - 1 : ℕ) : ZMod 2049) + 1 :=
        (congrArg (fun n : ℕ => (n : ZMod 2049)) hs).trans (Nat.cast_succ _)
      rw [this]; ring
    exact ((mem_startsOf.1 hc').2) (by rw [e]; exact hmem)

theorem sum_runLen_starts {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) :
    ∑ c ∈ startsOf P, runLen P c = P.card := by
  have h1 : ((startsOf P).sigma (fun c => Finset.range (runLen P c))).card = P.card := by
    refine Finset.card_bij (fun a _ => a.1 + (a.2 : ZMod 2049)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_sigma] at ha
      rw [Finset.mem_range] at ha
      exact runLen_mem ha.2
    · intro a ha b hb hab
      rw [Finset.mem_sigma, Finset.mem_range] at ha hb
      rcases le_total b.2 a.2 with h | h
      · obtain ⟨h1, h2⟩ := run_inj_aux ha.1 hb.1 ha.2 h hab
        exact Sigma.ext h1 (heq_of_eq h2)
      · obtain ⟨h1, h2⟩ := run_inj_aux hb.1 ha.1 hb.2 h hab.symm
        exact Sigma.ext h1.symm (heq_of_eq h2.symm)
    · intro x hx
      obtain ⟨c, hc, i, hi, hxe⟩ := exists_start hP hx
      exact ⟨⟨c, i⟩, by rw [Finset.mem_sigma, Finset.mem_range]; exact ⟨hc, hi⟩, hxe⟩
  rw [Finset.card_sigma] at h1
  simpa using h1

theorem list_sum_map_toFinset (f : ℕ → ℕ) : ∀ l : List ℕ, l.Nodup → (l.map f).sum = ∑ v ∈ l.toFinset, f v := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons, List.sum_cons, ih h.2]

theorem sum_map_of_nodup_mem {P : Finset (ZMod 2049)} (L : List ℕ) (hL : L.Nodup)
    (hmem : ∀ v : ℕ, v ∈ L ↔ v < 2049 ∧ (v : ZMod 2049) ∈ startsOf P) :
    (L.map (fun v : ℕ => runLen P (v : ZMod 2049))).sum = ∑ c ∈ startsOf P, runLen P c := by
  refine (list_sum_map_toFinset _ _ hL).trans ?_
  refine Finset.sum_nbij (fun v : ℕ => (v : ZMod 2049)) ?_ ?_ ?_ (fun v _ => rfl)
  · intro v hv
    rw [List.mem_toFinset] at hv
    exact ((hmem v).1 hv).2
  · intro v hv w hw hvw
    rw [Finset.mem_coe, List.mem_toFinset] at hv hw
    have h1 := ((hmem v).1 hv).1
    have h2 := ((hmem w).1 hw).1
    have := (ZMod.natCast_eq_natCast_iff' v w 2049).1 hvw
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  · intro c hc
    refine ⟨c.val, ?_, ZMod.natCast_zmod_val c⟩
    rw [Finset.mem_coe, List.mem_toFinset, hmem]
    exact ⟨ZMod.val_lt c, by rw [ZMod.natCast_zmod_val]; exact hc⟩

theorem sum_startVals {P : Finset (ZMod 2049)} :
    ((startVals P).map (fun v : ℕ => runLen P (v : ZMod 2049))).sum = ∑ c ∈ startsOf P, runLen P c :=
  sum_map_of_nodup_mem (startVals P) (startVals_nodup P) (fun v => mem_startVals)

theorem runsOfZ_eq (P : Finset (ZMod 2049)) :
    runsOfZ P = (startVals P).map (fun v : ℕ => runLen P (v : ZMod 2049)) := by
  have h : ∀ L : List ℕ, (L.map fun v : ℕ => runLen P (v : ZMod 2049)) =
      ((do let a ← L; pure (a : ZMod 2049)) : List (ZMod 2049)).map (runLen P) := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.map_cons] at ih ⊢
      simp [ih]
  unfold runsOfZ
  generalize startVals P = L
  first | exact (h L).symm | simp

theorem runsOfZ_sum {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) : (runsOfZ P).sum = P.card := by
  rw [runsOfZ_eq, sum_startVals]
  exact sum_runLen_starts hP

theorem image_cc_ne_univ {S : Finset Site} (h : ¬ IsFull S) : S.image cc ≠ Finset.univ := by
  intro himg
  apply h
  intro x
  have hx : cc x ∈ S.image cc := by rw [himg]; exact Finset.mem_univ _
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  rw [← cc_inj hyx]
  exact hy

theorem card_image_cc (S : Finset Site) : (S.image cc).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ h => cc_inj h)

theorem runsOf_sum {S : Finset Site} (h : ¬ IsFull S) {l : List ℕ} (hl : runsOf S = some l) : l.sum = S.card := by
  rw [runsOf_of_not_full h] at hl
  have hl' : runsOfZ (S.image cc) = l := Option.some.inj hl
  rw [← hl', runsOfZ_sum (image_cc_ne_univ h), card_image_cc]

#print axioms runLenAux_gt
#print axioms runLen_gt
#print axioms exists_start
#print axioms run_inj_aux
#print axioms sum_runLen_starts
#print axioms list_sum_map_toFinset
#print axioms sum_map_of_nodup_mem
#print axioms sum_startVals
#print axioms runsOfZ_eq
#print axioms runsOfZ_sum
#print axioms image_cc_ne_univ
#print axioms card_image_cc
#print axioms runsOf_sum
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
