import Uniform2752FinalPProductRankCertKDefs
import Uniform2752FinalPProductRankBridge1

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Soundness of the Kronecker-packed slice certificate of
`Uniform2752FinalPProductRankCertKDefs`:

`checkShapeSliceK_sound : checkShapeSliceK Bt Bs sh m kLo kHi = true → checkShapeSlice sh m kLo kHi = true`.

The proof runs the old corner fold (`accumStep`) and the packed fold (`stepK`) side by side.
* Total part: each packed entry is the value at `X = 2^Bt` of the old entry, where key `κ` maps to
  `X^κ` (`ev`). `mulTri` maps to multiplication by `triK`. The l1 norms of the old entries stay
  below the running bound.
* Send-shifted part: each packed entry is `ev` of a ghost list, the unfiltered and mask-grouped
  sum. The old entry is the ghost list's `filterActiveAB` at `k + m`. The grouping is exact
  (`sum_maskGroups`).
* Every list is canonical: strictly sorted keys `≤ 16·(m + kHi)` and nonzero values.
  Balanced-digit decoding then recovers the list (`decodeK_evO`). Canonical lists are determined by
  `evalPolyAB` (`canon_unique`).
No hypotheses: the two bound checks inside `checkShapeSliceK` are the only side conditions.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Uniform2754.ChainDetailed.Product.RankCert

/-! ### §1 Lists -/

theorem getD_addList' {α : Type} (f : α → α → α) (d : α) (hl : ∀ x, f x d = x)
    (hr : ∀ y, f d y = y) :
    ∀ (xs ys : List α) (i : ℕ), (addList f xs ys).getD i d = f (xs.getD i d) (ys.getD i d)
  | [], ys, i => by
      show ys.getD i d = f (([] : List α).getD i d) (ys.getD i d)
      rw [List.getD_nil, hr]
  | x :: xs, [], i => by
      show (x :: xs).getD i d = f ((x :: xs).getD i d) (([] : List α).getD i d)
      rw [List.getD_nil, hl]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, i + 1 => by
      show (f x y :: addList f xs ys).getD (i + 1) d = f ((x :: xs).getD (i + 1) d) ((y :: ys).getD (i + 1) d)
      rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact getD_addList' f d hl hr xs ys i

theorem getD_map' {α β : Type} (f : α → β) (d : α) (e : β) (he : f d = e) :
    ∀ (l : List α) (i : ℕ), (l.map f).getD i e = f (l.getD i d)
  | [], i => by rw [List.map_nil, List.getD_nil, List.getD_nil, he]
  | x :: l, 0 => rfl
  | x :: l, i + 1 => by
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]; exact getD_map' f d e he l i

theorem getD_replicate' {α : Type} (a d : α) :
    ∀ (n i : ℕ), (List.replicate n a).getD i d = if i < n then a else d
  | 0, i => by rw [List.replicate_zero, List.getD_nil, if_neg (by omega)]
  | n + 1, 0 => by rw [List.replicate_succ, if_pos (by omega)]; rfl
  | n + 1, i + 1 => by
      rw [List.replicate_succ, List.getD_cons_succ, getD_replicate' a d n i]
      by_cases h : i < n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

theorem addList_nil_right {α : Type} (f : α → α → α) (xs : List α) : addList f xs [] = xs := by
  cases xs <;> simp [addList]

theorem addList_nil_left {α : Type} (f : α → α → α) (ys : List α) : addList f [] ys = ys := by
  simp [addList]

theorem mergeAddPoly_nil_right (p : PolyAB) : mergeAddPoly p [] = p := by
  cases p with
  | nil => rfl
  | cons a ps => simp [mergeAddPoly, mergeAddFuel]

theorem mergeAddPoly_nil_left (q : PolyAB) : mergeAddPoly [] q = q := by
  cases q with
  | nil => rfl
  | cons a qs => simp [mergeAddPoly, mergeAddFuel]

theorem getBasisPoly_addBasisTowers (A T : List (List PolyAB)) (b i : ℕ) :
    getBasisPoly (addBasisTowers A T) b i =
      mergeAddPoly (getBasisPoly A b i) (getBasisPoly T b i) := by
  unfold getBasisPoly addBasisTowers addTower
  rw [getD_addList' (addList mergeAddPoly) [] (addList_nil_right _) (addList_nil_left _),
    getD_addList' mergeAddPoly [] mergeAddPoly_nil_right mergeAddPoly_nil_left]

theorem getD_addBasisK (A T : List (List ℤ)) (b i : ℕ) :
    ((addBasisK A T).getD b []).getD i 0 = (A.getD b []).getD i 0 + (T.getD b []).getD i 0 := by
  unfold addBasisK addTowerK
  rw [getD_addList' (addList Int.add) [] (addList_nil_right _) (addList_nil_left _),
    getD_addList' Int.add 0 (fun x => Int.add_zero x) (fun y => Int.zero_add y)]
  rfl

theorem getBasisPoly_nil (b i : ℕ) : getBasisPoly [] b i = [] := by simp [getBasisPoly]

theorem getBasisPoly_replicate (n L b i : ℕ) :
    getBasisPoly (List.replicate n (List.replicate L [])) b i = [] := by
  unfold getBasisPoly
  rw [getD_replicate']
  split_ifs <;> simp [getD_replicate']

theorem getD_replicateK (n L b i : ℕ) :
    ((List.replicate n (List.replicate L (0 : ℤ))).getD b []).getD i 0 = 0 := by
  rw [getD_replicate']
  split_ifs <;> simp [getD_replicate']

theorem getBasisPoly_map_scale (c : ℤ) (A : List (List PolyAB)) (b i : ℕ) :
    getBasisPoly (A.map fun tw => tw.map (scalePoly c)) b i = scalePoly c (getBasisPoly A b i) := by
  unfold getBasisPoly
  rw [getD_map' (fun tw : List PolyAB => tw.map (scalePoly c)) [] [] rfl,
    getD_map' (scalePoly c) [] [] (by simp [scalePoly])]

/-- Entry `(b, i)` of `l.map f` when `f d` is all defaults. -/
theorem getD_getD_map {α β : Type} (f : α → List β) (d : α) (e : β)
    (hd : ∀ i, (f d).getD i e = e) :
    ∀ (l : List α) (b i : ℕ), ((l.map f).getD b []).getD i e = (f (l.getD b d)).getD i e
  | [], b, i => by rw [List.map_nil, List.getD_nil, List.getD_nil, List.getD_nil, hd]
  | x :: l, 0, i => rfl
  | x :: l, b + 1, i => by
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]; exact getD_getD_map f d e hd l b i

/-! ### §2 Canonical lists, l1 and the packed value -/

/-- Canonical sparse list with keys at most `n`: strictly sorted keys, nonzero values. -/
def Good (n : ℕ) (p : PolyAB) : Prop :=
  p.Pairwise (·.1 < ·.1) ∧ ∀ kv ∈ p, kv.2 ≠ 0 ∧ kv.1 ≤ n

theorem good_nil (n : ℕ) : Good n [] := ⟨List.Pairwise.nil, fun _ h => by simp at h⟩

theorem good_mono {n n' : ℕ} (h : n ≤ n') {p : PolyAB} (hp : Good n p) : Good n' p :=
  ⟨hp.1, fun kv hkv => ⟨(hp.2 kv hkv).1, le_trans (hp.2 kv hkv).2 h⟩⟩

theorem mergeAddFuel_ne_zero :
    ∀ (fuel : ℕ) (p q : PolyAB), (∀ kv ∈ p, kv.2 ≠ 0) → (∀ kv ∈ q, kv.2 ≠ 0) →
      ∀ kv ∈ mergeAddFuel fuel p q, kv.2 ≠ 0
  | 0, p, q, hp, hq, kv, h => by
      simp only [mergeAddFuel, List.mem_append] at h
      rcases h with h | h
      · exact hp kv h
      · exact hq kv h
  | _ + 1, [], q, _, hq, kv, h => by
      simp only [mergeAddFuel] at h; exact hq kv h
  | _ + 1, (ka, va) :: ps, [], hp, _, kv, h => by
      simp only [mergeAddFuel] at h; exact hp kv h
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs, hp, hq, kv, h => by
      have hp' : ∀ u ∈ ps, u.2 ≠ 0 := fun u hu => hp u (List.mem_cons_of_mem _ hu)
      have hq' : ∀ u ∈ qs, u.2 ≠ 0 := fun u hu => hq u (List.mem_cons_of_mem _ hu)
      unfold mergeAddFuel at h
      by_cases h1 : ka < kb
      · rw [if_pos h1] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact hp _ (List.mem_cons_self ..)
        · exact mergeAddFuel_ne_zero fuel ps _ hp' hq kv h
      · rw [if_neg h1] at h
        by_cases h2 : kb < ka
        · rw [if_pos h2] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact hq _ (List.mem_cons_self ..)
          · exact mergeAddFuel_ne_zero fuel _ qs hp hq' kv h
        · rw [if_neg h2] at h
          by_cases hs0 : (va + vb == 0) = true
          · rw [if_pos hs0] at h
            exact mergeAddFuel_ne_zero fuel ps qs hp' hq' kv h
          · rw [if_neg hs0] at h
            rcases List.mem_cons.mp h with rfl | h
            · simpa using hs0
            · exact mergeAddFuel_ne_zero fuel ps qs hp' hq' kv h

theorem good_mergeAddPoly {n : ℕ} {p q : PolyAB} (hp : Good n p) (hq : Good n q) :
    Good n (mergeAddPoly p q) := by
  obtain ⟨hpw, hmem⟩ := mergeAddFuel_sorted_keys (p.length + q.length) p q le_rfl hp.1 hq.1
  refine ⟨hpw, fun kv hkv => ⟨mergeAddFuel_ne_zero _ p q (fun u hu => (hp.2 u hu).1)
    (fun u hu => (hq.2 u hu).1) kv hkv, ?_⟩⟩
  rcases hmem kv hkv with ⟨u, hu, heq⟩ | ⟨v, hv, heq⟩
  · rw [← heq]; exact (hp.2 u hu).2
  · rw [← heq]; exact (hq.2 v hv).2

theorem good_map (n n' : ℕ) (g : ℕ → ℕ) (hg : ∀ a b, a < b → g a < g b) (hgn : ∀ a, a ≤ n → g a ≤ n')
    (c : ℤ) (hc : c ≠ 0) {p : PolyAB} (hp : Good n p) :
    Good n' (p.map fun kv => (g kv.1, kv.2 * c)) := by
  refine ⟨List.pairwise_map.mpr (hp.1.imp fun h => hg _ _ h), fun kv hkv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hkv
  exact ⟨mul_ne_zero (hp.2 u hu).1 hc, hgn _ (hp.2 u hu).2⟩

theorem good_scalePoly {n : ℕ} (c : ℤ) {p : PolyAB} (hp : Good n p) : Good n (scalePoly c p) := by
  unfold scalePoly
  split_ifs with hc
  · exact good_nil n
  · exact good_map n n (fun k => k) (fun _ _ h => h) (fun _ h => h) c (by simpa using hc) hp

theorem good_shiftScalePoly {n : ℕ} (d : ℕ) (c : ℤ) {p : PolyAB} (hp : Good n p) :
    Good (n + d) (shiftScalePoly d c p) := by
  unfold shiftScalePoly
  split_ifs with hc
  · exact good_nil _
  · exact good_map n (n + d) (fun k => k + d) (fun _ _ h => by omega) (fun _ h => by omega) c
      (by simpa using hc) hp

theorem good_mulTri {n : ℕ} {p : PolyAB} (hp : Good n p) (c10 c01 c00 : ℤ) :
    Good (n + 16) (mulTri p c10 c01 c00) :=
  good_mergeAddPoly
    (good_mergeAddPoly (good_mono (by omega) (good_scalePoly c00 hp))
      (good_mono (by omega) (good_shiftScalePoly 1 c01 hp)))
    (good_shiftScalePoly 16 c10 hp)

theorem filterActiveAB_cons (km : ℕ) (sgn : ℤ) (k : ℕ) (v : ℤ) (ps : PolyAB) :
    filterActiveAB km sgn ((k, v) :: ps) =
      if (k >>> 4) + (k &&& 15) < km then (k, sgn * v) :: filterActiveAB km sgn ps
      else filterActiveAB km sgn ps := rfl

theorem mem_filterActiveAB (km : ℕ) (sgn : ℤ) :
    ∀ (p : PolyAB) (kv : ℕ × ℤ), kv ∈ filterActiveAB km sgn p → ∃ u ∈ p, kv = (u.1, sgn * u.2)
  | [], kv, h => by simp [filterActiveAB] at h
  | (k, v) :: ps, kv, h => by
      rw [filterActiveAB_cons] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨(k, v), List.mem_cons_self .., rfl⟩
        · obtain ⟨u, hu, e⟩ := mem_filterActiveAB km sgn ps kv h
          exact ⟨u, List.mem_cons_of_mem _ hu, e⟩
      · obtain ⟨u, hu, e⟩ := mem_filterActiveAB km sgn ps kv h
        exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

theorem good_filterActiveAB {n : ℕ} (km : ℕ) {sgn : ℤ} (hs : sgn ≠ 0) :
    ∀ {p : PolyAB}, Good n p → Good n (filterActiveAB km sgn p)
  | [], _ => by simpa [filterActiveAB] using good_nil n
  | (k, v) :: ps, hp => by
      obtain ⟨hlt, hps⟩ := List.pairwise_cons.mp hp.1
      have hgs : Good n ps := ⟨hps, fun u hu => hp.2 u (List.mem_cons_of_mem _ hu)⟩
      have ih := good_filterActiveAB km hs hgs
      rw [filterActiveAB_cons]
      split_ifs
      · refine ⟨List.pairwise_cons.mpr ⟨fun u hu => ?_, ih.1⟩, fun u hu => ?_⟩
        · obtain ⟨w, hw, rfl⟩ := mem_filterActiveAB km sgn ps u hu
          exact hlt w hw
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨mul_ne_zero hs (hp.2 (k, v) (List.mem_cons_self ..)).1,
              (hp.2 (k, v) (List.mem_cons_self ..)).2⟩
          · exact ih.2 u hu
      · exact ih

/-- l1 norm of the values of a sparse list. -/
def l1 (p : PolyAB) : ℕ := (p.map fun kv => kv.2.natAbs).sum

theorem l1_cons (k : ℕ) (v : ℤ) (ps : PolyAB) : l1 ((k, v) :: ps) = v.natAbs + l1 ps := by
  simp [l1]

theorem l1_nil : l1 [] = 0 := rfl

theorem natAbs_le_l1_of_mem {p : PolyAB} {kv : ℕ × ℤ} (h : kv ∈ p) : kv.2.natAbs ≤ l1 p := by
  induction p with
  | nil => simp at h
  | cons u ps ih =>
      rcases u with ⟨k, v⟩
      rw [l1_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega

theorem natAbs_evalPolyAB_le (p : PolyAB) (k : ℕ) : (evalPolyAB p k).natAbs ≤ l1 p := by
  induction p with
  | nil => simp [evalPolyAB_nil, l1_nil]
  | cons u ps ih =>
      rcases u with ⟨k', v⟩
      rw [evalPolyAB_cons, l1_cons]
      refine le_trans (Int.natAbs_add_le _ _) ?_
      split_ifs <;> simp <;> omega

theorem l1_mergeAddFuel : ∀ (fuel : ℕ) (p q : PolyAB), l1 (mergeAddFuel fuel p q) ≤ l1 p + l1 q
  | 0, p, q => by simp [mergeAddFuel, l1, List.sum_append]
  | _ + 1, [], q => by simp [mergeAddFuel, l1_nil]
  | _ + 1, (ka, va) :: ps, [] => by simp [mergeAddFuel, l1_nil]
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs => by
      unfold mergeAddFuel
      by_cases h1 : ka < kb
      · rw [if_pos h1]
        have := l1_mergeAddFuel fuel ps ((kb, vb) :: qs)
        simp only [l1_cons] at this ⊢; omega
      · rw [if_neg h1]
        by_cases h2 : kb < ka
        · rw [if_pos h2]
          have := l1_mergeAddFuel fuel ((ka, va) :: ps) qs
          simp only [l1_cons] at this ⊢; omega
        · rw [if_neg h2]
          by_cases hs0 : (va + vb == 0) = true
          · rw [if_pos hs0]
            have := l1_mergeAddFuel fuel ps qs; simp only [l1_cons]; omega
          · rw [if_neg hs0]
            simp only [l1_cons]
            have := l1_mergeAddFuel fuel ps qs
            have := Int.natAbs_add_le va vb; omega

theorem l1_mergeAddPoly (p q : PolyAB) : l1 (mergeAddPoly p q) ≤ l1 p + l1 q :=
  l1_mergeAddFuel _ p q

theorem l1_map_mul (g : ℕ → ℕ) (c : ℤ) :
    ∀ p : PolyAB, l1 (p.map fun kv => (g kv.1, kv.2 * c)) = c.natAbs * l1 p
  | [] => by simp [l1_nil]
  | (k, v) :: ps => by
      rw [List.map_cons, l1_cons, l1_cons, l1_map_mul g c ps, Int.natAbs_mul]; ring

theorem l1_scalePoly (c : ℤ) (p : PolyAB) : l1 (scalePoly c p) = c.natAbs * l1 p := by
  unfold scalePoly
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, l1_nil]
  · exact l1_map_mul (fun k => k) c p

theorem l1_shiftScalePoly (d : ℕ) (c : ℤ) (p : PolyAB) :
    l1 (shiftScalePoly d c p) = c.natAbs * l1 p := by
  unfold shiftScalePoly
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, l1_nil]
  · exact l1_map_mul (fun k => k + d) c p

theorem l1_mulTri (p : PolyAB) (c : ℤ × ℤ × ℤ) :
    l1 (mulTri p c.1 c.2.1 c.2.2) ≤ l1 p * normTri c := by
  unfold mulTri
  have h1 := l1_mergeAddPoly (mergeAddPoly (scalePoly c.2.2 p) (shiftScalePoly 1 c.2.1 p))
    (shiftScalePoly 16 c.1 p)
  have h2 := l1_mergeAddPoly (scalePoly c.2.2 p) (shiftScalePoly 1 c.2.1 p)
  rw [l1_scalePoly, l1_shiftScalePoly] at h2
  rw [l1_shiftScalePoly] at h1
  unfold normTri
  nlinarith

/-- Packed value at radix `X`: key `κ` counted from `k0` maps to `X ^ (κ - k0)`. -/
def evO (X : ℤ) (k0 : ℕ) (p : PolyAB) : ℤ := (p.map fun kv => kv.2 * X ^ (kv.1 - k0)).sum

/-- Packed value at radix `X`, key `κ ↦ X ^ κ`. -/
def ev (X : ℤ) (p : PolyAB) : ℤ := (p.map fun kv => kv.2 * X ^ kv.1).sum

theorem evO_zero (X : ℤ) (p : PolyAB) : evO X 0 p = ev X p := by simp [evO, ev]

theorem ev_nil (X : ℤ) : ev X [] = 0 := rfl

theorem ev_cons (X : ℤ) (k : ℕ) (v : ℤ) (ps : PolyAB) :
    ev X ((k, v) :: ps) = v * X ^ k + ev X ps := by simp [ev]

theorem ev_mergeAddFuel (X : ℤ) :
    ∀ (fuel : ℕ) (p q : PolyAB), ev X (mergeAddFuel fuel p q) = ev X p + ev X q
  | 0, p, q => by simp [mergeAddFuel, ev, List.sum_append]
  | _ + 1, [], q => by simp [mergeAddFuel, ev_nil]
  | _ + 1, (ka, va) :: ps, [] => by simp [mergeAddFuel, ev_nil]
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs => by
      unfold mergeAddFuel
      by_cases h1 : ka < kb
      · rw [if_pos h1, ev_cons, ev_mergeAddFuel X fuel ps ((kb, vb) :: qs), ev_cons X ka va ps]
        ring
      · rw [if_neg h1]
        by_cases h2 : kb < ka
        · rw [if_pos h2, ev_cons, ev_mergeAddFuel X fuel ((ka, va) :: ps) qs, ev_cons X kb vb qs]
          ring
        · rw [if_neg h2]
          have hkeq : ka = kb := by omega
          subst hkeq
          by_cases hs0 : (va + vb == 0) = true
          · rw [if_pos hs0, ev_mergeAddFuel X fuel ps qs, ev_cons X ka va ps, ev_cons X ka vb qs]
            have hv0 : va + vb = 0 := beq_iff_eq.mp hs0
            linear_combination (-(X ^ ka)) * hv0
          · rw [if_neg hs0, ev_cons, ev_mergeAddFuel X fuel ps qs, ev_cons X ka va ps,
              ev_cons X ka vb qs]
            ring

theorem ev_mergeAddPoly (X : ℤ) (p q : PolyAB) : ev X (mergeAddPoly p q) = ev X p + ev X q :=
  ev_mergeAddFuel X _ p q

theorem ev_map_mul (X : ℤ) (g : ℕ → ℕ) (c h : ℤ) (hg : ∀ k, X ^ g k = h * X ^ k) :
    ∀ p : PolyAB, ev X (p.map fun kv => (g kv.1, kv.2 * c)) = c * h * ev X p
  | [] => by simp [ev_nil]
  | (k, v) :: ps => by
      rw [List.map_cons, ev_cons, ev_cons, ev_map_mul X g c h hg ps, hg]; ring

theorem ev_scalePoly (X c : ℤ) (p : PolyAB) : ev X (scalePoly c p) = c * ev X p := by
  unfold scalePoly
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, ev_nil]
  · have := ev_map_mul X (fun k => k) c 1 (fun k => by simp) p
    rw [this]; ring

theorem ev_shiftScalePoly (X : ℤ) (d : ℕ) (c : ℤ) (p : PolyAB) :
    ev X (shiftScalePoly d c p) = c * X ^ d * ev X p := by
  unfold shiftScalePoly
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, ev_nil]
  · exact ev_map_mul X (fun k => k + d) c (X ^ d) (fun k => by rw [pow_add]; ring) p

theorem triK_eq (X X16 : ℤ) (c : ℤ × ℤ × ℤ) : triK X X16 c = c.2.2 + c.2.1 * X + c.1 * X16 := rfl

theorem ev_mulTri (X : ℤ) (p : PolyAB) (c : ℤ × ℤ × ℤ) :
    ev X (mulTri p c.1 c.2.1 c.2.2) = ev X p * triK X (X ^ 16) c := by
  unfold mulTri
  rw [ev_mergeAddPoly, ev_mergeAddPoly, ev_scalePoly, ev_shiftScalePoly, ev_shiftScalePoly,
    triK_eq]
  ring

/-! ### §3 Canonical lists are determined by `evalPolyAB` -/

theorem evalPolyAB_eq_zero_of_lt {k : ℕ} :
    ∀ {p : PolyAB}, (∀ kv ∈ p, k < kv.1) → evalPolyAB p k = 0
  | [], _ => rfl
  | (k', v) :: ps, h => by
      have h1 := h (k', v) (List.mem_cons_self ..)
      rw [evalPolyAB_cons, if_neg (by simp at h1; omega),
        evalPolyAB_eq_zero_of_lt (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      simp

theorem evalPolyAB_head {k : ℕ} {v : ℤ} {ps : PolyAB}
    (hp : ((k, v) :: ps).Pairwise (·.1 < ·.1)) : evalPolyAB ((k, v) :: ps) k = v := by
  obtain ⟨hlt, _⟩ := List.pairwise_cons.mp hp
  rw [evalPolyAB_cons, if_pos rfl, evalPolyAB_eq_zero_of_lt (fun u hu => hlt u hu)]
  simp

theorem canon_unique : ∀ (p q : PolyAB), p.Pairwise (·.1 < ·.1) → q.Pairwise (·.1 < ·.1) →
    (∀ kv ∈ p, kv.2 ≠ 0) → (∀ kv ∈ q, kv.2 ≠ 0) →
    (∀ k, evalPolyAB p k = evalPolyAB q k) → p = q
  | [], [], _, _, _, _, _ => rfl
  | [], (k, v) :: qs, _, hq, _, hq0, he => by
      exfalso
      have h := he k
      rw [evalPolyAB_nil, evalPolyAB_head hq] at h
      exact hq0 (k, v) (List.mem_cons_self ..) h.symm
  | (k, v) :: ps, [], hp, _, hp0, _, he => by
      exfalso
      have h := he k
      rw [evalPolyAB_nil, evalPolyAB_head hp] at h
      exact hp0 (k, v) (List.mem_cons_self ..) h
  | (k1, v1) :: ps, (k2, v2) :: qs, hp, hq, hp0, hq0, he => by
      obtain ⟨hlt1, hps⟩ := List.pairwise_cons.mp hp
      obtain ⟨hlt2, hqs⟩ := List.pairwise_cons.mp hq
      have hk : k1 = k2 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have e := he k1
          rw [evalPolyAB_head hp, evalPolyAB_eq_zero_of_lt (p := (k2, v2) :: qs)
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact h
              · exact lt_trans h (hlt2 u hu))] at e
          exact hp0 (k1, v1) (List.mem_cons_self ..) e
        · have e := he k2
          rw [evalPolyAB_head hq, evalPolyAB_eq_zero_of_lt (p := (k1, v1) :: ps)
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu
              · exact h
              · exact lt_trans h (hlt1 u hu))] at e
          exact hq0 (k2, v2) (List.mem_cons_self ..) e.symm
      subst hk
      have hv : v1 = v2 := by
        have e := he k1
        rwa [evalPolyAB_head hp, evalPolyAB_head hq] at e
      subst hv
      have ht : ∀ k, evalPolyAB ps k = evalPolyAB qs k := by
        intro k
        have e := he k
        rw [evalPolyAB_cons, evalPolyAB_cons] at e
        linarith
      rw [canon_unique ps qs hps hqs (fun u hu => hp0 u (List.mem_cons_of_mem _ hu))
        (fun u hu => hq0 u (List.mem_cons_of_mem _ hu)) ht]

theorem good_unique {n : ℕ} {p q : PolyAB} (hp : Good n p) (hq : Good n q)
    (he : ∀ k, evalPolyAB p k = evalPolyAB q k) : p = q :=
  canon_unique p q hp.1 hq.1 (fun u hu => (hp.2 u hu).1) (fun u hu => (hq.2 u hu).1) he

/-! ### §4 Towers -/

/-- The common shape of the four tower recursions. -/
def towerG {α β : Type} (emit : ℕ → α → β) (step : α → α) (kLo : ℕ) : ℕ → ℕ → α → List β
  | 0, kCur, p => if kLo ≤ kCur then [emit kCur p] else []
  | rem + 1, kCur, p =>
      if kLo ≤ kCur then emit kCur p :: towerG emit step kLo rem (kCur + 1) (step p)
      else towerG emit step kLo rem (kCur + 1) (step p)

theorem towerG_getD {α β : Type} (emit : ℕ → α → β) (step : α → α) (kLo : ℕ) (d : β) :
    ∀ (rem kCur : ℕ) (p : α) (i : ℕ),
      (towerG emit step kLo rem kCur p).getD i d =
        if kLo - kCur + i ≤ rem then emit (kCur + (kLo - kCur + i)) (step^[kLo - kCur + i] p)
        else d
  | 0, kCur, p, i => by
      simp only [towerG]
      by_cases h : kLo ≤ kCur
      · rw [if_pos h]
        rcases i with _ | i
        · simp [show kLo - kCur = 0 by omega]
        · simp
      · rw [if_neg h, if_neg (by omega)]; simp
  | rem + 1, kCur, p, i => by
      simp only [towerG]
      have ih := towerG_getD emit step kLo d rem (kCur + 1) (step p)
      by_cases h : kLo ≤ kCur
      · rw [if_pos h]
        rcases i with _ | i
        · simp [show kLo - kCur = 0 by omega]
        · rw [List.getD_cons_succ, ih i, show kLo - (kCur + 1) = 0 by omega,
            show kLo - kCur = 0 by omega]
          simp only [Nat.zero_add]
          rw [Function.iterate_succ_apply]
          by_cases hi : i ≤ rem
          · rw [if_pos hi, if_pos (by omega), show kCur + 1 + i = kCur + (i + 1) by omega]
          · rw [if_neg hi, if_neg (by omega)]
      · rw [if_neg h, ih i]
        have e : kLo - kCur + i = (kLo - (kCur + 1) + i) + 1 := by omega
        rw [e, Function.iterate_succ_apply,
          show kCur + (kLo - (kCur + 1) + i + 1) = kCur + 1 + (kLo - (kCur + 1) + i) by omega]
        by_cases hi : kLo - (kCur + 1) + i ≤ rem
        · rw [if_pos hi, if_pos (by omega)]
        · rw [if_neg hi, if_neg (by omega)]

theorem towerG_map {α β γ δ : Type} (emit : ℕ → α → β) (step : α → α) (emit' : ℕ → γ → δ)
    (step' : γ → γ) (g : β → δ) (h : α → γ) (hemit : ∀ k q, g (emit k q) = emit' k (h q))
    (hstep : ∀ q, h (step q) = step' (h q)) (kLo : ℕ) :
    ∀ (rem kCur : ℕ) (p : α),
      (towerG emit step kLo rem kCur p).map g = towerG emit' step' kLo rem kCur (h p)
  | 0, kCur, p => by simp only [towerG]; split_ifs <;> simp [hemit]
  | rem + 1, kCur, p => by
      simp only [towerG]
      split_ifs <;> simp [hemit, hstep, towerG_map emit step emit' step' g h hemit hstep kLo rem]

theorem buildTotKTower_eq (c : ℤ × ℤ × ℤ) (cs : ℤ) (kLo : ℕ) :
    ∀ (rem kCur : ℕ) (p : PolyAB), buildTotKTower c cs kLo rem kCur p =
      towerG (fun _ q => scalePoly cs q) (fun q => mulTri q c.1 c.2.1 c.2.2) kLo rem kCur p
  | 0, kCur, p => by simp only [buildTotKTower, towerG]
  | rem + 1, kCur, p => by simp only [buildTotKTower, towerG, buildTotKTower_eq c cs kLo rem]

theorem buildShfMaskKTower_eq (c : ℤ × ℤ × ℤ) (sgn : ℤ) (m kLo : ℕ) :
    ∀ (rem kCur : ℕ) (p : PolyAB), buildShfMaskKTower c sgn m kLo rem kCur p =
      towerG (fun kk q => if kk == 0 then [] else filterActiveAB (kk + m) sgn q)
        (fun q => mulTri q c.1 c.2.1 c.2.2) kLo rem kCur p
  | 0, kCur, p => by simp only [buildShfMaskKTower, towerG]
  | rem + 1, kCur, p => by
      simp only [buildShfMaskKTower, towerG, buildShfMaskKTower_eq c sgn m kLo rem]

theorem totTowerK_eq (t cs : ℤ) (kLo : ℕ) :
    ∀ (rem kCur : ℕ) (v : ℤ), totTowerK t cs kLo rem kCur v =
      towerG (fun _ v => Int.mul cs v) (fun v => Int.mul v t) kLo rem kCur v
  | 0, kCur, v => by simp only [totTowerK, towerG]
  | rem + 1, kCur, v => by simp only [totTowerK, towerG, totTowerK_eq t cs kLo rem]

theorem shfTowerK_eq (t sgn : ℤ) (kLo : ℕ) :
    ∀ (rem kCur : ℕ) (v : ℤ), shfTowerK t sgn kLo rem kCur v =
      towerG (fun kk v => if kk == 0 then 0 else Int.mul sgn v) (fun v => Int.mul v t)
        kLo rem kCur v
  | 0, kCur, v => by simp only [shfTowerK, towerG]
  | rem + 1, kCur, v => by simp only [shfTowerK, towerG, shfTowerK_eq t sgn kLo rem]

/-- Unfiltered send-shifted tower with weight `w` (the ghost of `buildShfMaskKTower`). -/
def ghostTower (c : ℤ × ℤ × ℤ) (w : ℤ) (kLo : ℕ) : ℕ → ℕ → PolyAB → List PolyAB :=
  towerG (fun kk q => if kk == 0 then [] else scalePoly w q) (fun q => mulTri q c.1 c.2.1 c.2.2)
    kLo

theorem mulTri_nil (c10 c01 c00 : ℤ) : mulTri [] c10 c01 c00 = [] := by
  simp [mulTri, scalePoly, shiftScalePoly, mergeAddPoly, mergeAddFuel]

theorem iter_mulTri_nil (c : ℤ × ℤ × ℤ) (j : ℕ) :
    (fun q => mulTri q c.1 c.2.1 c.2.2)^[j] [] = [] :=
  Function.iterate_fixed (mulTri_nil _ _ _) j

theorem ev_iter (X : ℤ) (c : ℤ × ℤ × ℤ) :
    ∀ (j : ℕ) (p : PolyAB),
      ev X ((fun q => mulTri q c.1 c.2.1 c.2.2)^[j] p) = ev X p * triK X (X ^ 16) c ^ j
  | 0, p => by simp
  | j + 1, p => by
      rw [Function.iterate_succ_apply, ev_iter X c j, ev_mulTri, pow_succ]; ring

theorem intIter (t : ℤ) : ∀ (j : ℕ) (v : ℤ), (fun v => Int.mul v t)^[j] v = v * t ^ j
  | 0, v => by simp
  | j + 1, v => by
      rw [Function.iterate_succ_apply, intIter t j, pow_succ]
      show v * t * t ^ j = v * (t ^ j * t); ring

theorem good_iter (c : ℤ × ℤ × ℤ) :
    ∀ (j n : ℕ) {p : PolyAB}, Good n p → Good (n + 16 * j) ((fun q => mulTri q c.1 c.2.1 c.2.2)^[j] p)
  | 0, n, p, hp => by simpa using hp
  | j + 1, n, p, hp => by
      rw [Function.iterate_succ_apply]
      have := good_iter c j (n + 16) (good_mulTri hp c.1 c.2.1 c.2.2)
      exact good_mono (by omega) this

theorem l1_iter (c : ℤ × ℤ × ℤ) :
    ∀ (j : ℕ) (p : PolyAB),
      l1 ((fun q => mulTri q c.1 c.2.1 c.2.2)^[j] p) ≤ l1 p * normTri c ^ j
  | 0, p => by simp
  | j + 1, p => by
      rw [Function.iterate_succ_apply]
      refine le_trans (l1_iter c j _) ?_
      rw [pow_succ]
      calc l1 (mulTri p c.1 c.2.1 c.2.2) * normTri c ^ j
          ≤ l1 p * normTri c * normTri c ^ j := Nat.mul_le_mul_right _ (l1_mulTri p c)
        _ = l1 p * (normTri c ^ j * normTri c) := by ring

theorem powTri_iter (c : ℤ × ℤ × ℤ) :
    ∀ (n : ℕ) (p : PolyAB), powTri n c.1 c.2.1 c.2.2 p = (fun q => mulTri q c.1 c.2.1 c.2.2)^[n] p
  | 0, p => rfl
  | n + 1, p => by rw [Function.iterate_succ_apply, ← powTri_iter c n]; rfl

theorem powTriK_eq (t : ℤ) : ∀ (n : ℕ) (v : ℤ), powTriK t n v = v * t ^ n
  | 0, v => by simp [powTriK]
  | n + 1, v => by
      rw [powTriK, powTriK_eq t n, pow_succ]; show v * t * t ^ n = v * (t ^ n * t); ring

theorem towerFactor_ge (c : ℤ × ℤ × ℤ) {j kHi : ℕ} (hj : j ≤ kHi) :
    normTri c ^ j ≤ towerFactor c kHi := by
  unfold towerFactor
  calc normTri c ^ j ≤ (max 1 (normTri c)) ^ j := Nat.pow_le_pow_left (le_max_right _ _) _
    _ ≤ (max 1 (normTri c)) ^ kHi := Nat.pow_le_pow_right (by omega) hj

/-! ### §5 Bases -/

theorem buildBasesK_eq (X : ℤ) (uM : Bool) (m : ℕ) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    buildBasesK X (X ^ 16) uM m f sl = (buildBases uM m f sl).map (ev X) := by
  have hu : ev X [(0, 1)] = 1 := by simp [ev]
  cases uM
  · simp only [buildBasesK, buildBases, Bool.not_false, if_true, List.map_cons, List.map_nil,
      powTriK_eq, powTri_iter, ev_iter, hu]
  · simp only [buildBasesK, buildBases, Bool.not_true, Bool.false_eq_true, if_false,
      List.map_cons, List.map_nil, powTriK_eq, powTri_iter, ev_mulTri, ev_iter, hu]
    rfl

theorem good_buildBases (uM : Bool) (m : ℕ) (hm : uM = true → 1 ≤ m) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (b : ℕ) :
    Good (16 * m) ((buildBases uM m f sl).getD b []) := by
  have hu : Good 0 [(0, 1)] := ⟨by simp, fun kv hkv => by simp at hkv; subst hkv; simp⟩
  cases uM
  · simp only [buildBases, Bool.not_false, if_true]
    rcases b with _ | b
    · simpa [powTri_iter] using good_iter f m 0 hu
    · simpa using good_nil _
  · have hm1 := hm rfl
    simp only [buildBases, Bool.not_true, Bool.false_eq_true, if_false]
    have he : Good (16 * (m - 1)) (powTri (m - 1) f.1 f.2.1 f.2.2 [(0, 1)]) := by
      simpa [powTri_iter] using good_iter f (m - 1) 0 hu
    have hmul : ∀ c : ℤ × ℤ × ℤ,
        Good (16 * m) (mulTri (powTri (m - 1) f.1 f.2.1 f.2.2 [(0, 1)]) c.1 c.2.1 c.2.2) :=
      fun c => good_mono (by omega) (good_mulTri he c.1 c.2.1 c.2.2)
    rcases b with _ | _ | _ | _ | _ | b
    · exact hmul f
    · exact hmul sl.1
    · exact hmul sl.2.1
    · exact hmul sl.2.2.1
    · exact hmul sl.2.2.2
    · simpa using good_nil _

theorem l1_buildBases (uM : Bool) (m : ℕ) (f : ℤ × ℤ × ℤ)
    (sl : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (b : ℕ) :
    l1 ((buildBases uM m f sl).getD b []) ≤ baseBound uM m f sl := by
  have hu : l1 [(0, 1)] = 1 := by simp [l1]
  cases uM
  · simp only [buildBases, baseBound, Bool.not_false, if_true]
    rcases b with _ | b
    · simpa [powTri_iter, hu] using l1_iter f m [(0, 1)]
    · simp [l1_nil]
  · simp only [buildBases, baseBound, Bool.not_true, Bool.false_eq_true, if_false]
    have he : l1 (powTri (m - 1) f.1 f.2.1 f.2.2 [(0, 1)]) ≤ normTri f ^ (m - 1) := by
      simpa [powTri_iter, hu] using l1_iter f (m - 1) [(0, 1)]
    have hmul : ∀ c : ℤ × ℤ × ℤ, normTri c ≤ max (normTri f) (max (normTri sl.1)
        (max (normTri sl.2.1) (max (normTri sl.2.2.1) (normTri sl.2.2.2)))) →
        l1 (mulTri (powTri (m - 1) f.1 f.2.1 f.2.2 [(0, 1)]) c.1 c.2.1 c.2.2) ≤
          normTri f ^ (m - 1) * max (normTri f) (max (normTri sl.1)
            (max (normTri sl.2.1) (max (normTri sl.2.2.1) (normTri sl.2.2.2)))) :=
      fun c hc => le_trans (l1_mulTri _ c) (Nat.mul_le_mul he hc)
    rcases b with _ | _ | _ | _ | _ | b
    · exact hmul f (by simp)
    · exact hmul sl.1 (by simp)
    · exact hmul sl.2.1 (by simp)
    · exact hmul sl.2.2.1 (by simp)
    · exact hmul sl.2.2.2 (by simp)
    · simp [l1_nil]

/-! ### §6 Tower entries -/

/-- Old total towers of a corner. -/
def towersTot (uM : Bool) (m kLo kHi : ℕ) (cs : ℤ) (d : SlotData) : List (List PolyAB) :=
  (buildBases uM m d.2.1 d.2.2).map fun p0 => buildTotKTower d.1 cs kLo kHi 0 p0

/-- Old send-shifted towers of one mask. -/
def towersShfOld (uM : Bool) (m kLo kHi mask : ℕ) (d : SlotData) : List (List PolyAB) :=
  (buildBases uM m d.2.1 d.2.2).map fun p0 =>
    buildShfMaskKTower d.1 (maskSign mask) m kLo kHi 0 p0

/-- Ghost towers of one mask group. -/
def towersGhost (uM : Bool) (m kLo kHi : ℕ) (w : ℤ) (d : SlotData) : List (List PolyAB) :=
  (buildBases uM m d.2.1 d.2.2).map fun p0 => ghostTower d.1 w kLo kHi 0 p0

def maskStepOld (N st : ℕ) (pt : Corner) (uM : Bool) (m kLo kHi : ℕ) (A : List (List PolyAB))
    (mask : ℕ) : List (List PolyAB) :=
  addBasisTowers A (towersShfOld uM m kLo kHi mask (slotPolysCorner N st pt mask uBase))

def groupStepG (uM : Bool) (m kLo kHi : ℕ) (A : List (List PolyAB)) (wd : ℤ × SlotData) :
    List (List PolyAB) :=
  addBasisTowers A (if wd.1 == 0 then [] else towersGhost uM m kLo kHi wd.1 wd.2)

/-- The `j`-th tower polynomial of basis `b` for slot data `d`. -/
def towerPoly (uM : Bool) (m b j : ℕ) (d : SlotData) : PolyAB :=
  (fun q => mulTri q d.1.1 d.1.2.1 d.1.2.2)^[j] ((buildBases uM m d.2.1 d.2.2).getD b [])

theorem getBasisPoly_towersTot (uM : Bool) (m kLo kHi : ℕ) (cs : ℤ) (d : SlotData) (b i : ℕ) :
    getBasisPoly (towersTot uM m kLo kHi cs d) b i =
      if kLo + i ≤ kHi then scalePoly cs (towerPoly uM m b (kLo + i) d) else [] := by
  unfold getBasisPoly towersTot towerPoly
  rw [getD_getD_map _ [] [] (fun i => by
    rw [buildTotKTower_eq, towerG_getD]; split_ifs <;> simp [iter_mulTri_nil, scalePoly])]
  rw [buildTotKTower_eq, towerG_getD]
  simp

theorem getBasisPoly_towersShfOld (uM : Bool) (m kLo kHi mask : ℕ) (d : SlotData) (b i : ℕ) :
    getBasisPoly (towersShfOld uM m kLo kHi mask d) b i =
      if kLo + i ≤ kHi then
        (if kLo + i == 0 then []
         else filterActiveAB (kLo + i + m) (maskSign mask) (towerPoly uM m b (kLo + i) d))
      else [] := by
  unfold getBasisPoly towersShfOld towerPoly
  rw [getD_getD_map _ [] [] (fun i => by
    rw [buildShfMaskKTower_eq, towerG_getD]
    split_ifs <;> simp [iter_mulTri_nil, filterActiveAB])]
  rw [buildShfMaskKTower_eq, towerG_getD]
  simp

theorem getBasisPoly_towersGhost (uM : Bool) (m kLo kHi : ℕ) (w : ℤ) (d : SlotData) (b i : ℕ) :
    getBasisPoly (towersGhost uM m kLo kHi w d) b i =
      if kLo + i ≤ kHi then
        (if kLo + i == 0 then [] else scalePoly w (towerPoly uM m b (kLo + i) d))
      else [] := by
  unfold getBasisPoly towersGhost towerPoly ghostTower
  rw [getD_getD_map _ [] [] (fun i => by
    rw [towerG_getD]; split_ifs <;> simp [iter_mulTri_nil, scalePoly])]
  rw [towerG_getD]
  simp

theorem good_towerPoly (uM : Bool) (m kHi : ℕ) (hm : uM = true → 1 ≤ m) (b j : ℕ) (hj : j ≤ kHi)
    (d : SlotData) : Good (16 * (m + kHi)) (towerPoly uM m b j d) :=
  good_mono (by omega) (good_iter d.1 j (16 * m) (good_buildBases uM m hm d.2.1 d.2.2 b))

theorem l1_towerPoly (uM : Bool) (m kHi b j : ℕ) (hj : j ≤ kHi) (d : SlotData) :
    l1 (towerPoly uM m b j d) ≤ baseBound uM m d.2.1 d.2.2 * towerFactor d.1 kHi :=
  le_trans (l1_iter d.1 j _)
    (Nat.mul_le_mul (l1_buildBases uM m d.2.1 d.2.2 b) (towerFactor_ge d.1 hj))

theorem maskSign_ne_zero (mask : ℕ) : maskSign mask ≠ 0 := by
  unfold maskSign; split <;> decide

/-! ### §7 Packed accumulators track `ev` of lists -/

/-- Entry `(b, i)` of the packed accumulator is `ev X` of entry `(b, i)` of `A`. -/
def RelK (X : ℤ) (AK : List (List ℤ)) (A : List (List PolyAB)) : Prop :=
  ∀ b i, (AK.getD b []).getD i 0 = ev X (getBasisPoly A b i)

theorem relK_map (X : ℤ) (T : List (List PolyAB)) : RelK X (T.map (List.map (ev X))) T := by
  intro b i
  unfold getBasisPoly
  rw [getD_map' (List.map (ev X)) [] [] rfl, getD_map' (ev X) [] 0 rfl]

theorem relK_add {X : ℤ} {AK BK : List (List ℤ)} {A B : List (List PolyAB)} (hA : RelK X AK A)
    (hB : RelK X BK B) : RelK X (addBasisK AK BK) (addBasisTowers A B) := by
  intro b i
  rw [getD_addBasisK, getBasisPoly_addBasisTowers, ev_mergeAddPoly, hA b i, hB b i]

theorem relK_scale {X : ℤ} (c : ℤ) {AK : List (List ℤ)} {A : List (List PolyAB)}
    (hA : RelK X AK A) :
    RelK X (AK.map fun tw => tw.map (Int.mul c)) (A.map fun tw => tw.map (scalePoly c)) := by
  intro b i
  rw [getBasisPoly_map_scale, ev_scalePoly, ← hA b i,
    getD_map' (fun tw : List ℤ => tw.map (Int.mul c)) [] [] rfl,
    getD_map' (Int.mul c) 0 0 (Int.mul_zero c)]
  rfl

theorem relK_replicate (X : ℤ) (n L : ℕ) :
    RelK X (List.replicate n (List.replicate L 0)) (List.replicate n (List.replicate L [])) := by
  intro b i
  rw [getD_replicateK, getBasisPoly_replicate, ev_nil]

theorem towersTotK_eq (X : ℤ) (uM : Bool) (m kLo kHi : ℕ) (cs : ℤ) (d : SlotData) :
    towersTotK X (X ^ 16) uM m kLo kHi cs d =
      (towersTot uM m kLo kHi cs d).map (List.map (ev X)) := by
  unfold towersTotK towersTot
  rw [buildBasesK_eq, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [totTowerK_eq, buildTotKTower_eq]
  exact (towerG_map _ _ _ _ (ev X) (ev X) (fun k q => by rw [ev_scalePoly]; try rfl)
    (fun q => by rw [ev_mulTri]; try rfl) kLo kHi 0 p).symm

theorem towersShfK_eq (X : ℤ) (uM : Bool) (m kLo kHi : ℕ) (w : ℤ) (d : SlotData) :
    towersShfK X (X ^ 16) uM m kLo kHi w d =
      (towersGhost uM m kLo kHi w d).map (List.map (ev X)) := by
  unfold towersShfK towersGhost ghostTower
  rw [buildBasesK_eq, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [shfTowerK_eq]
  exact (towerG_map _ _ _ _ (ev X) (ev X)
    (fun k q => by split_ifs <;> simp only [ev_nil, ev_scalePoly] <;> rfl)
    (fun q => by rw [ev_mulTri]; try rfl) kLo kHi 0 p).symm

theorem relK_groupFold (X : ℤ) (uM : Bool) (m kLo kHi : ℕ) :
    ∀ (gs : List (ℤ × SlotData)) (MK : List (List ℤ)) (M : List (List PolyAB)), RelK X MK M →
      RelK X (gs.foldl (groupStepK X (X ^ 16) uM m kLo kHi) MK) (gs.foldl (groupStepG uM m kLo kHi) M)
  | [], MK, M, h => h
  | wd :: gs, MK, M, h => by
      simp only [List.foldl_cons]
      refine relK_groupFold X uM m kLo kHi gs _ _ ?_
      unfold groupStepK groupStepG
      by_cases hw : (wd.1 == 0) = true
      · rw [if_pos hw, if_pos hw]
        intro b i
        rw [h b i, getBasisPoly_addBasisTowers, getBasisPoly_nil, mergeAddPoly_nil_right]
      · rw [if_neg hw, if_neg hw, towersShfK_eq]
        exact relK_add h (relK_map X _)

/-! ### §8 Folds of entrywise sums -/

theorem fold_eval {γ : Type} (f : γ → List (List PolyAB)) (b i k : ℕ) :
    ∀ (l : List γ) (A : List (List PolyAB)),
      evalPolyAB (getBasisPoly (l.foldl (fun A x => addBasisTowers A (f x)) A) b i) k =
        evalPolyAB (getBasisPoly A b i) k + (l.map fun x => evalPolyAB (getBasisPoly (f x) b i) k).sum
  | [], A => by simp
  | x :: l, A => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [fold_eval f b i k l, getBasisPoly_addBasisTowers, evalPolyAB_mergeAddPoly]
      ring

theorem fold_good {γ : Type} (f : γ → List (List PolyAB)) (n b i : ℕ)
    (hf : ∀ x, Good n (getBasisPoly (f x) b i)) :
    ∀ (l : List γ) (A : List (List PolyAB)), Good n (getBasisPoly A b i) →
      Good n (getBasisPoly (l.foldl (fun A x => addBasisTowers A (f x)) A) b i)
  | [], A, h => h
  | x :: l, A, h => by
      simp only [List.foldl_cons]
      refine fold_good f n b i hf l _ ?_
      rw [getBasisPoly_addBasisTowers]
      exact good_mergeAddPoly h (hf x)

theorem fold_l1 {γ : Type} (f : γ → List (List PolyAB)) (b i : ℕ) :
    ∀ (l : List γ) (A : List (List PolyAB)),
      l1 (getBasisPoly (l.foldl (fun A x => addBasisTowers A (f x)) A) b i) ≤
        l1 (getBasisPoly A b i) + (l.map fun x => l1 (getBasisPoly (f x) b i)).sum
  | [], A => by simp
  | x :: l, A => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      refine le_trans (fold_l1 f b i l _) ?_
      rw [getBasisPoly_addBasisTowers]
      have := l1_mergeAddPoly (getBasisPoly A b i) (getBasisPoly (f x) b i)
      omega

theorem groupBound_fold (uM : Bool) (m kHi : ℕ) (g : ℤ × SlotData → ℕ)
    (hg : ∀ wd, g wd ≤ if wd.1 == 0 then 0
      else wd.1.natAbs * baseBound uM m wd.2.2.1 wd.2.2.2 * towerFactor wd.2.1 kHi) :
    ∀ (gs : List (ℤ × SlotData)) (a : ℕ), a + (gs.map g).sum ≤ gs.foldl (groupBound uM m kHi) a
  | [], a => by simp
  | wd :: gs, a => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      refine le_trans ?_ (groupBound_fold uM m kHi g hg gs _)
      have h := hg wd
      unfold groupBound
      split_ifs at h ⊢ <;> omega

/-! ### §9 Mask grouping -/

theorem sum_addGroup (Φ : SlotData → ℤ) :
    ∀ (g : List (ℤ × SlotData)) (w : ℤ) (d : SlotData),
      ((addGroup g w d).map fun e => e.1 * Φ e.2).sum = (g.map fun e => e.1 * Φ e.2).sum + w * Φ d
  | [], w, d => by simp [addGroup]
  | (v, e) :: rest, w, d => by
      by_cases h : e = d
      · subst h; simp [addGroup]; ring
      · simp only [addGroup, if_neg h, List.map_cons, List.sum_cons, sum_addGroup Φ rest w d]
        ring

theorem sum_maskGroups (N st : ℕ) (pt : Corner) (Φ : SlotData → ℤ) (masks : List ℕ) :
    ((maskGroups N st pt masks).map fun e => e.1 * Φ e.2).sum =
      (masks.map fun mask => maskSign mask * Φ (slotPolysCorner N st pt mask uBase)).sum := by
  have key : ∀ (ms : List ℕ) (g0 : List (ℤ × SlotData)),
      ((ms.foldl (fun g mask => addGroup g (maskSign mask) (slotPolysCorner N st pt mask uBase))
        g0).map fun e => e.1 * Φ e.2).sum =
      (g0.map fun e => e.1 * Φ e.2).sum +
        (ms.map fun mask => maskSign mask * Φ (slotPolysCorner N st pt mask uBase)).sum := by
    intro ms
    induction ms with
    | nil => intro g0; simp
    | cons mask ms ih =>
        intro g0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, sum_addGroup]; ring
  unfold maskGroups
  rw [key]; simp

/-! ### §10 One corner -/

theorem accumStep_fst (sh m kLo kHi : ℕ) (acc : List (List PolyAB) × List (List PolyAB))
    (pt : Corner) :
    (accumStep sh m kLo kHi acc pt).1 =
      if pt.cs == 0 then acc.1
      else addBasisTowers acc.1 (towersTot (useMarkedOf sh m) m kLo kHi pt.cs
        (slotPolysCorner (shapeRadix sh) (shapeStart sh) pt 0 1)) := rfl

theorem accumStep_snd (sh m kLo kHi : ℕ) (acc : List (List PolyAB) × List (List PolyAB))
    (pt : Corner) :
    (accumStep sh m kLo kHi acc pt).2 =
      if (pt.cf == 0 || kHi == 0) then acc.2
      else addBasisTowers acc.2
        (((masksOf sh m).foldl
          (maskStepOld (shapeRadix sh) (shapeStart sh) pt (useMarkedOf sh m) m kLo kHi)
          (List.replicate (if useMarkedOf sh m then 5 else 1) (List.replicate (kHi + 1 - kLo) []))).map
          fun tw => tw.map (scalePoly pt.cf)) := rfl

/-- Old masks against ghost groups on one corner. -/
theorem corner_eval (N st : ℕ) (pt : Corner) (uM : Bool) (m kLo kHi : ℕ) (masks : List ℕ)
    (A0 : List (List PolyAB)) (hA0 : ∀ b i, getBasisPoly A0 b i = []) (b i k : ℕ) :
    evalPolyAB (getBasisPoly (masks.foldl (maskStepOld N st pt uM m kLo kHi) A0) b i) k =
      if kLo + i = 0 then 0
      else if (k >>> 4) + (k &&& 15) < kLo + i + m then
        evalPolyAB (getBasisPoly ((maskGroups N st pt masks).foldl (groupStepG uM m kLo kHi) A0)
          b i) k
      else 0 := by
  let Φ : SlotData → ℤ := fun d =>
    if kLo + i ≤ kHi then (if kLo + i = 0 then 0 else evalPolyAB (towerPoly uM m b (kLo + i) d) k)
    else 0
  have hO := fold_eval (fun mask => towersShfOld uM m kLo kHi mask (slotPolysCorner N st pt mask uBase))
    b i k masks A0
  have hG := fold_eval (fun wd : ℤ × SlotData =>
    if wd.1 == 0 then [] else towersGhost uM m kLo kHi wd.1 wd.2) b i k (maskGroups N st pt masks) A0
  have hO' : (masks.foldl (maskStepOld N st pt uM m kLo kHi) A0) =
      masks.foldl (fun A x => addBasisTowers A
        (towersShfOld uM m kLo kHi x (slotPolysCorner N st pt x uBase))) A0 := rfl
  have hG' : ((maskGroups N st pt masks).foldl (groupStepG uM m kLo kHi) A0) =
      (maskGroups N st pt masks).foldl (fun A x => addBasisTowers A
        (if x.1 == 0 then [] else towersGhost uM m kLo kHi x.1 x.2)) A0 := rfl
  rw [hO', hG', hO, hG, hA0, evalPolyAB_nil, zero_add, zero_add]
  have hmaskE : ∀ mask, evalPolyAB (getBasisPoly (towersShfOld uM m kLo kHi mask
      (slotPolysCorner N st pt mask uBase)) b i) k =
      if kLo + i = 0 then 0 else if (k >>> 4) + (k &&& 15) < kLo + i + m then
        maskSign mask * Φ (slotPolysCorner N st pt mask uBase) else 0 := by
    intro mask
    rw [getBasisPoly_towersShfOld]
    simp only [Φ]
    by_cases h1 : kLo + i ≤ kHi
    · simp only [if_pos h1]
      by_cases h0 : kLo + i = 0
      · have hb : (kLo + i == 0) = true := by simpa using h0
        simp only [if_pos hb, if_pos h0, evalPolyAB_nil]
      · have hb : ¬ (kLo + i == 0) = true := by simpa using h0
        simp only [if_neg hb, if_neg h0, evalPolyAB_filterActiveAB]
    · simp only [if_neg h1, evalPolyAB_nil]
      split_ifs <;> simp
  have hgrpE : ∀ wd : ℤ × SlotData, evalPolyAB (getBasisPoly
      (if wd.1 == 0 then [] else towersGhost uM m kLo kHi wd.1 wd.2) b i) k = wd.1 * Φ wd.2 := by
    intro wd
    by_cases hw : (wd.1 == 0) = true
    · rw [if_pos hw, getBasisPoly_nil, evalPolyAB_nil, beq_iff_eq.mp hw, zero_mul]
    · rw [if_neg hw, getBasisPoly_towersGhost]
      simp only [Φ]
      by_cases h1 : kLo + i ≤ kHi
      · simp only [if_pos h1]
        by_cases h0 : kLo + i = 0
        · have hb : (kLo + i == 0) = true := by simpa using h0
          simp only [if_pos hb, if_pos h0, evalPolyAB_nil, mul_zero]
        · have hb : ¬ (kLo + i == 0) = true := by simpa using h0
          simp only [if_neg hb, if_neg h0, evalPolyAB_scalePoly]
      · simp only [if_neg h1, evalPolyAB_nil, mul_zero]
  rw [List.map_congr_left (fun mask _ => hmaskE mask), List.map_congr_left (fun wd _ => hgrpE wd),
    sum_maskGroups]
  by_cases h0 : kLo + i = 0
  · simp only [if_pos h0]; simp
  · by_cases ha : (k >>> 4) + (k &&& 15) < kLo + i + m
    · simp only [if_neg h0, if_pos ha]
    · simp only [if_neg h0, if_neg ha]; simp

/-! ### §11 The fold invariant -/

/-- The packed state tracks the old accumulator (total part) and a ghost list (send-shifted). -/
def Inv (Xt Xs : ℤ) (m kLo kHi : ℕ) (old : List (List PolyAB) × List (List PolyAB)) (s : StK) :
    Prop :=
  RelK Xt s.1.1 old.1 ∧
  (∀ b i, Good (16 * (m + kHi)) (getBasisPoly old.1 b i) ∧ l1 (getBasisPoly old.1 b i) ≤ s.2.1) ∧
  ∃ G : List (List PolyAB), RelK Xs s.1.2 G ∧
    ∀ b i, Good (16 * (m + kHi)) (getBasisPoly G b i) ∧ l1 (getBasisPoly G b i) ≤ s.2.2 ∧
      Good (16 * (m + kHi)) (getBasisPoly old.2 b i) ∧
      ∀ k, evalPolyAB (getBasisPoly old.2 b i) k =
        if kLo + i = 0 then 0
        else if (k >>> 4) + (k &&& 15) < kLo + i + m then evalPolyAB (getBasisPoly G b i) k
        else 0

theorem useMarkedOf_m (sh m : ℕ) : useMarkedOf sh m = true → 1 ≤ m := by
  intro h; simp [useMarkedOf] at h; omega

theorem inv_init (Xt Xs : ℤ) (sh m kLo kHi : ℕ) :
    Inv Xt Xs m kLo kHi (accumInit sh m kLo kHi) (initK sh m kLo kHi) := by
  refine ⟨relK_replicate _ _ _, fun b i => ?_, ⟨_, relK_replicate _ _ _, fun b i => ?_⟩⟩
  · show Good _ (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) ∧
      l1 (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) ≤ 0
    rw [getBasisPoly_replicate]; exact ⟨good_nil _, Nat.zero_le _⟩
  · show Good _ (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) ∧
      l1 (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) ≤ 0 ∧
      Good _ (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) ∧ _
    rw [getBasisPoly_replicate]
    refine ⟨good_nil _, Nat.zero_le _, good_nil _, fun k => ?_⟩
    show evalPolyAB (getBasisPoly (List.replicate _ (List.replicate _ [])) b i) k = _
    rw [getBasisPoly_replicate]
    simp [evalPolyAB_nil]

theorem inv_step (Xt Xs : ℤ) (sh m kLo kHi : ℕ) (old : List (List PolyAB) × List (List PolyAB))
    (s : StK) (pt : Corner) (h : Inv Xt Xs m kLo kHi old s) :
    Inv Xt Xs m kLo kHi (accumStep sh m kLo kHi old pt)
      (stepK Xt (Xt ^ 16) Xs (Xs ^ 16) sh m kLo kHi s pt) := by
  obtain ⟨hR, hT, G, hRG, hS⟩ := h
  have hum := useMarkedOf_m sh m
  set uM := useMarkedOf sh m with huM
  set d0 := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt 0 1
  refine ⟨?_, ?_, ?_⟩
  · show RelK Xt (if pt.cs == 0 then s.1.1 else addBasisK s.1.1 (towersTotK Xt (Xt ^ 16) uM m kLo kHi pt.cs d0)) _
    rw [accumStep_fst]
    by_cases hcs : (pt.cs == 0) = true
    · rw [if_pos hcs, if_pos hcs]; exact hR
    · rw [if_neg hcs, if_neg hcs, towersTotK_eq]; exact relK_add hR (relK_map Xt _)
  · intro b i
    show Good _ (getBasisPoly (accumStep sh m kLo kHi old pt).1 b i) ∧ _ ≤
      (if pt.cs == 0 then s.2.1 else s.2.1 + pt.cs.natAbs * baseBound uM m d0.2.1 d0.2.2 *
        towerFactor d0.1 kHi)
    rw [accumStep_fst]
    by_cases hcs : (pt.cs == 0) = true
    · rw [if_pos hcs, if_pos hcs]; exact hT b i
    · rw [if_neg hcs, if_neg hcs, getBasisPoly_addBasisTowers, getBasisPoly_towersTot]
      obtain ⟨hg, hl⟩ := hT b i
      by_cases hk : kLo + i ≤ kHi
      · rw [if_pos hk]
        refine ⟨good_mergeAddPoly hg (good_scalePoly _ (good_towerPoly uM m kHi hum b _ hk d0)), ?_⟩
        refine le_trans (l1_mergeAddPoly _ _) (Nat.add_le_add hl ?_)
        rw [l1_scalePoly, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (l1_towerPoly uM m kHi b (kLo + i) hk d0)
      · rw [if_neg hk, mergeAddPoly_nil_right]
        exact ⟨hg, le_trans hl (Nat.le_add_right _ _)⟩
  · by_cases hcf : (pt.cf == 0 || kHi == 0) = true
    · refine ⟨G, ?_, fun b i => ?_⟩
      · show RelK Xs (if (pt.cf == 0 || kHi == 0) then s.1.2 else _) G
        rw [if_pos hcf]; exact hRG
      · show _ ∧ _ ≤ (if (pt.cf == 0 || kHi == 0) then s.2.2 else _) ∧ _
        rw [if_pos hcf, accumStep_snd, if_pos hcf]; exact hS b i
    · set N := shapeRadix sh
      set st := shapeStart sh
      set gs := maskGroups N st pt (masksOf sh m)
      set initO : List (List PolyAB) :=
        List.replicate (if uM then 5 else 1) (List.replicate (kHi + 1 - kLo) [])
      set GC := gs.foldl (groupStepG uM m kLo kHi) initO
      have hinit : ∀ b i, getBasisPoly initO b i = [] := fun b i => getBasisPoly_replicate _ _ b i
      have hGC : RelK Xs (gs.foldl (groupStepK Xs (Xs ^ 16) uM m kLo kHi)
          (List.replicate (if uM then 5 else 1) (List.replicate (kHi + 1 - kLo) 0))) GC :=
        relK_groupFold Xs uM m kLo kHi gs _ _ (relK_replicate Xs _ _)
      refine ⟨addBasisTowers G (GC.map fun tw => tw.map (scalePoly pt.cf)), ?_, fun b i => ?_⟩
      · show RelK Xs (if (pt.cf == 0 || kHi == 0) then s.1.2 else _) _
        rw [if_neg hcf]
        exact relK_add hRG (relK_scale pt.cf hGC)
      · show _ ∧ _ ≤ (if (pt.cf == 0 || kHi == 0) then s.2.2 else _) ∧ _
        rw [if_neg hcf, accumStep_snd, if_neg hcf, getBasisPoly_addBasisTowers,
          getBasisPoly_addBasisTowers, getBasisPoly_map_scale, getBasisPoly_map_scale]
        obtain ⟨hGg, hGl, hOg, hOe⟩ := hS b i
        have hGCdef : GC = gs.foldl (fun A x => addBasisTowers A
            (if x.1 == 0 then [] else towersGhost uM m kLo kHi x.1 x.2)) initO := rfl
        have hgood_ghost : ∀ wd : ℤ × SlotData, Good (16 * (m + kHi)) (getBasisPoly
            (if wd.1 == 0 then [] else towersGhost uM m kLo kHi wd.1 wd.2) b i) := by
          intro wd
          split_ifs
          · rw [getBasisPoly_nil]; exact good_nil _
          · rw [getBasisPoly_towersGhost]
            split_ifs with h1 h0
            · exact good_nil _
            · exact good_scalePoly _ (good_towerPoly uM m kHi hum b _ h1 wd.2)
            · exact good_nil _
        have hGCg : Good (16 * (m + kHi)) (getBasisPoly GC b i) := by
          rw [hGCdef]
          exact fold_good _ _ b i hgood_ghost gs initO (by rw [hinit]; exact good_nil _)
        have hGCl : l1 (getBasisPoly GC b i) ≤ gs.foldl (groupBound uM m kHi) 0 := by
          rw [hGCdef]
          refine le_trans (fold_l1 _ b i gs initO) ?_
          rw [hinit, l1_nil]
          refine groupBound_fold uM m kHi _ (fun wd => ?_) gs 0
          split_ifs with hw
          · simp [getBasisPoly_nil, l1_nil]
          · rw [getBasisPoly_towersGhost]
            split_ifs with h1 h0
            · simp [l1_nil]
            · rw [l1_scalePoly, Nat.mul_assoc]
              exact Nat.mul_le_mul_left _ (l1_towerPoly uM m kHi b _ h1 wd.2)
            · simp [l1_nil]
        have hOdef : (masksOf sh m).foldl (maskStepOld N st pt uM m kLo kHi) initO =
            (masksOf sh m).foldl (fun A x => addBasisTowers A
              (towersShfOld uM m kLo kHi x (slotPolysCorner N st pt x uBase))) initO := rfl
        have hOg' : Good (16 * (m + kHi)) (getBasisPoly
            ((masksOf sh m).foldl (maskStepOld N st pt uM m kLo kHi) initO) b i) := by
          rw [hOdef]
          refine fold_good _ _ b i (fun mask => ?_) _ initO (by rw [hinit]; exact good_nil _)
          rw [getBasisPoly_towersShfOld]
          split_ifs with h1 h0
          · exact good_nil _
          · exact good_filterActiveAB _ (maskSign_ne_zero mask)
              (good_towerPoly uM m kHi hum b _ h1 _)
          · exact good_nil _
        have hce := corner_eval N st pt uM m kLo kHi (masksOf sh m) initO hinit b i
        refine ⟨good_mergeAddPoly hGg (good_scalePoly _ hGCg), ?_,
          good_mergeAddPoly hOg (good_scalePoly _ hOg'), fun k => ?_⟩
        · refine le_trans (l1_mergeAddPoly _ _) (Nat.add_le_add hGl ?_)
          rw [l1_scalePoly]
          exact Nat.mul_le_mul_left _ hGCl
        · rw [evalPolyAB_mergeAddPoly, evalPolyAB_mergeAddPoly, evalPolyAB_scalePoly,
            evalPolyAB_scalePoly, hOe k, hce k]
          split_ifs <;> ring

theorem inv_fold (Xt Xs : ℤ) (sh m kLo kHi : ℕ) :
    ∀ (pts : List Corner) (old : List (List PolyAB) × List (List PolyAB)) (s : StK),
      Inv Xt Xs m kLo kHi old s →
      Inv Xt Xs m kLo kHi (pts.foldl (accumStep sh m kLo kHi) old)
        (pts.foldl (stepK Xt (Xt ^ 16) Xs (Xs ^ 16) sh m kLo kHi) s)
  | [], _, _, h => h
  | pt :: pts, old, s, h => by
      simp only [List.foldl_cons]
      exact inv_fold Xt Xs sh m kLo kHi pts _ _ (inv_step Xt Xs sh m kLo kHi old s pt h)

theorem inv_accum (Bt Bs sh m kLo kHi : ℕ) :
    Inv (Int.ofNat (2 ^ Bt)) (Int.ofNat (2 ^ Bs)) m kLo kHi (accumCornersC sh m kLo kHi)
      (accumCornersK Bt Bs sh m kLo kHi) := by
  have e : ∀ B : ℕ, Int.ofNat (2 ^ (16 * B)) = (Int.ofNat (2 ^ B)) ^ 16 := by
    intro B; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  unfold accumCornersK accumCornersC
  rw [e Bt, e Bs]
  exact inv_fold _ _ sh m kLo kHi _ _ _ (inv_init _ _ sh m kLo kHi)

/-! ### §12 Decoding -/

theorem digit_eq (X c e : ℤ) (hX : 0 < X) (h1 : 2 * c < X) (h2 : -X < 2 * c) :
    (if X ≤ 2 * ((c + X * e) % X) then (c + X * e) % X - X else (c + X * e) % X) = c ∧
      (c + X * e - c) / X = e := by
  have hr : (c + X * e) % X = c % X := Int.add_mul_emod_self_left c X e
  have hq : (c + X * e - c) / X = e := by
    rw [show c + X * e - c = X * e by ring]; exact Int.mul_ediv_cancel_left e hX.ne'
  refine ⟨?_, hq⟩
  rw [hr]
  by_cases hc : 0 ≤ c
  · rw [Int.emod_eq_of_lt hc (by omega), if_neg (by omega)]
  · have h3 : (c + X) % X = c % X := by simpa using Int.add_mul_emod_self_left c X 1
    have h4 : (c + X) % X = c + X := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← h3, h4, if_pos (by omega)]; ring

theorem decodeK_zero (B : ℕ) : ∀ (F k : ℕ), decodeK B F k 0 = []
  | 0, _ => rfl
  | F + 1, k => by
      have hX : (0 : ℤ) < Int.ofNat (2 ^ B) := by rw [Int.ofNat_eq_natCast]; positivity
      simp only [decodeK]
      generalize Int.ofNat (2 ^ B) = Y at hX ⊢
      have hY : ¬ (Y ≤ 2 * 0) := by omega
      rw [Int.zero_emod, if_neg hY, sub_zero, Int.zero_ediv, if_pos (show ((0 : ℤ) == 0) = true from rfl)]
      exact decodeK_zero B F (k + 1)

theorem evO_succ (X : ℤ) (k0 : ℕ) :
    ∀ (p : PolyAB), (∀ kv ∈ p, k0 < kv.1) → evO X k0 p = X * evO X (k0 + 1) p
  | [], _ => by simp [evO]
  | (k, v) :: ps, h => by
      have hk := h (k, v) (List.mem_cons_self ..)
      have ih := evO_succ X k0 ps (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp only [evO, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, show k - k0 = (k - (k0 + 1)) + 1 by simp at hk; omega, pow_succ]
      ring

theorem decodeK_evO (B : ℕ) : ∀ (F k0 : ℕ) (p : PolyAB), p.Pairwise (·.1 < ·.1) →
    (∀ kv ∈ p, kv.2 ≠ 0 ∧ k0 ≤ kv.1 ∧ kv.1 < k0 + F ∧ 2 * kv.2.natAbs < 2 ^ B) →
    decodeK B F k0 (evO (Int.ofNat (2 ^ B)) k0 p) = p
  | 0, k0, [], _, _ => rfl
  | 0, k0, kv :: _, _, h => by have := h kv (List.mem_cons_self ..); omega
  | F + 1, k0, [], _, _ => by
      rw [show evO (Int.ofNat (2 ^ B)) k0 [] = 0 from rfl]; exact decodeK_zero B (F + 1) k0
  | F + 1, k0, (k, c) :: rest, hp, h => by
      obtain ⟨hlt, hrest⟩ := List.pairwise_cons.mp hp
      have hX : (0 : ℤ) < Int.ofNat (2 ^ B) := by rw [Int.ofNat_eq_natCast]; positivity
      obtain ⟨hc0, hk0, hkF, hcB⟩ := h (k, c) (List.mem_cons_self ..)
      have hcX : 2 * c < Int.ofNat (2 ^ B) ∧ -Int.ofNat (2 ^ B) < 2 * c := by
        have hB : (2 : ℤ) * (c.natAbs : ℤ) < ((2 ^ B : ℕ) : ℤ) := by exact_mod_cast hcB
        rw [Int.ofNat_eq_natCast]
        generalize ((2 ^ B : ℕ) : ℤ) = Y at hB ⊢
        rcases Int.natAbs_eq c with hc | hc <;> constructor <;> omega
      simp only at hk0 hkF
      by_cases hk : k = k0
      · subst hk
        have hv : evO (Int.ofNat (2 ^ B)) k ((k, c) :: rest) =
            c + Int.ofNat (2 ^ B) * evO (Int.ofNat (2 ^ B)) (k + 1) rest := by
          rw [← evO_succ _ k rest (fun u hu => hlt u hu)]
          simp [evO]
        obtain ⟨hd, hq⟩ := digit_eq (Int.ofNat (2 ^ B)) c (evO (Int.ofNat (2 ^ B)) (k + 1) rest)
          hX hcX.1 hcX.2
        rw [hv]
        simp only [decodeK]
        rw [hd, hq, if_neg (by simpa using hc0)]
        congr 1
        exact decodeK_evO B F (k + 1) rest hrest (fun u hu => by
          obtain ⟨a1, a2, a3, a4⟩ := h u (List.mem_cons_of_mem _ hu)
          have := hlt u hu
          exact ⟨a1, by omega, by omega, a4⟩)
      · have hall : ∀ u ∈ (k, c) :: rest, k0 < u.1 := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · simp; omega
          · have := hlt u hu; simp at this ⊢; omega
        have hv : evO (Int.ofNat (2 ^ B)) k0 ((k, c) :: rest) =
            0 + Int.ofNat (2 ^ B) * evO (Int.ofNat (2 ^ B)) (k0 + 1) ((k, c) :: rest) := by
          rw [zero_add]; exact evO_succ _ k0 _ hall
        obtain ⟨hd, hq⟩ := digit_eq (Int.ofNat (2 ^ B)) 0
          (evO (Int.ofNat (2 ^ B)) (k0 + 1) ((k, c) :: rest)) hX (by linarith) (by linarith)
        rw [hv]
        simp only [decodeK]
        rw [hd, hq]
        simp only [beq_self_eq_true, if_true]
        exact decodeK_evO B F (k0 + 1) _ hp (fun u hu => by
          obtain ⟨a1, a2, a3, a4⟩ := h u hu
          have := hall u hu
          exact ⟨a1, by omega, by omega, a4⟩)

theorem decode_good (B n : ℕ) (p : PolyAB) (hp : Good n p) (hl : 2 * l1 p < 2 ^ B) :
    decodeK B (n + 1) 0 (ev (Int.ofNat (2 ^ B)) p) = p := by
  rw [← evO_zero]
  exact decodeK_evO B (n + 1) 0 p hp.1 (fun kv hkv => by
    have := natAbs_le_l1_of_mem hkv
    have := hp.2 kv hkv
    exact ⟨this.1, Nat.zero_le _, by omega, by omega⟩)

/-! ### §13 Decoded accumulator -/

theorem shfFinish_getD (Bs F m kLo : ℕ) :
    ∀ (tw : List ℤ) (j i : ℕ), (shfFinish Bs F m kLo j tw).getD i [] =
      if kLo + (j + i) == 0 then []
      else filterActiveAB (kLo + (j + i) + m) 1 (decodeK Bs F 0 (tw.getD i 0))
  | [], j, i => by simp [shfFinish, decodeK_zero, filterActiveAB]
  | v :: r, j, 0 => by simp [shfFinish]
  | v :: r, j, i + 1 => by
      rw [show shfFinish Bs F m kLo j (v :: r) = _ :: shfFinish Bs F m kLo (j + 1) r from rfl,
        List.getD_cons_succ, shfFinish_getD Bs F m kLo r (j + 1) i, List.getD_cons_succ,
        show j + 1 + i = j + (i + 1) by omega]

theorem getBasisPoly_finish_fst (Bt Bs m kLo kHi : ℕ) (A : List (List ℤ) × List (List ℤ))
    (b i : ℕ) :
    getBasisPoly (finishK Bt Bs m kLo kHi A).1 b i =
      decodeK Bt (16 * (m + kHi) + 1) 0 ((A.1.getD b []).getD i 0) := by
  unfold getBasisPoly finishK
  rw [getD_map' (fun tw : List ℤ => tw.map (decodeK Bt (16 * (m + kHi) + 1) 0)) [] [] rfl,
    getD_map' (decodeK Bt (16 * (m + kHi) + 1) 0) 0 [] (decodeK_zero _ _ _)]

theorem getBasisPoly_finish_snd (Bt Bs m kLo kHi : ℕ) (A : List (List ℤ) × List (List ℤ))
    (b i : ℕ) :
    getBasisPoly (finishK Bt Bs m kLo kHi A).2 b i =
      if kLo + i == 0 then []
      else filterActiveAB (kLo + i + m) 1 (decodeK Bs (16 * (m + kHi) + 1) 0 ((A.2.getD b []).getD i 0)) := by
  unfold getBasisPoly finishK
  rw [getD_map' (shfFinish Bs (16 * (m + kHi) + 1) m kLo 0) [] [] rfl, shfFinish_getD]
  simp

theorem checkFromAcc_congr (sh m kLo kHi : ℕ) (A A' : List (List PolyAB) × List (List PolyAB))
    (h1 : ∀ b i, getBasisPoly A.1 b i = getBasisPoly A'.1 b i)
    (h2 : ∀ b i, getBasisPoly A.2 b i = getBasisPoly A'.2 b i) :
    checkFromAcc sh m kLo kHi A = checkFromAcc sh m kLo kHi A' := by
  unfold checkFromAcc checkOneGroup
  simp only [h1, h2]

/-! ### §14 Soundness -/

/-- **Soundness of the packed slice certificate.** If `checkShapeSliceK Bt Bs sh m kLo kHi`
evaluates to `true`, then so does the master slice certificate `checkShapeSlice sh m kLo kHi`
(through `RankCertEq.checkShapeSliceC_eq`). -/
theorem checkShapeSliceK_sound (Bt Bs sh m kLo kHi : ℕ)
    (h : checkShapeSliceK Bt Bs sh m kLo kHi = true) : checkShapeSlice sh m kLo kHi = true := by
  rw [← checkShapeSliceC_eq]
  unfold checkShapeSliceC
  unfold checkShapeSliceK checkFromStK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hls⟩, hc⟩ := h
  obtain ⟨hR, hT, G, hRG, hS⟩ := inv_accum Bt Bs sh m kLo kHi
  rw [← hc]
  refine checkFromAcc_congr sh m kLo kHi _ _ (fun b i => ?_) (fun b i => ?_)
  · obtain ⟨hg, hl⟩ := hT b i
    rw [getBasisPoly_finish_fst, hR b i, decode_good Bt _ _ hg (by omega)]
  · obtain ⟨hGg, hGl, hOg, hOe⟩ := hS b i
    rw [getBasisPoly_finish_snd, hRG b i, decode_good Bs _ _ hGg (by omega)]
    by_cases h0 : kLo + i = 0
    · rw [if_pos (by simpa using h0)]
      exact good_unique hOg (good_nil _) (fun k => by rw [hOe k, if_pos h0, evalPolyAB_nil])
    · rw [if_neg (by simpa using h0)]
      refine good_unique hOg (good_filterActiveAB _ one_ne_zero hGg) (fun k => ?_)
      rw [hOe k, if_neg h0, evalPolyAB_filterActiveAB]
      split_ifs <;> ring

end Uniform2754.ChainDetailed.Product.RankCert
