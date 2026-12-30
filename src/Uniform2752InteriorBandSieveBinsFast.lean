import Uniform2752InteriorBandSieveAggFast

/-!
`bins(i)` as dense vectors over `low`, for evaluation: `binsVec i M eta col`
lists `bins i M eta low col` for `low = 0 … 128` (`binsVec_get`), for `M < 34`,
`col < 21`. It reads `agg` from `aggVec`, `erasures` from `erasV` (the
recurrence on whole vectors, `erasV_get`), and the gaps from the agg vectors
(`gapHas_eq`). The erasure sum collapses: for `low > 0` only `d = g - low`
counts, for `low = 0` every `d ≥ g` does (`wt`).
-/

namespace Uniform2752InteriorBandSieveBinsFast
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveAggFast

/-! ## Folds as sums -/

theorem foldl_add_sum {α : Type} (f : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add_sum f l]
    omega

theorem foldl_ite_sum {α : Type} (c : α → Prop) [DecidablePred c] (f : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun acc x => if c x then acc + f x else acc) a = a + (l.map fun x => if c x then f x else 0).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases h : c x
    · rw [if_pos h, foldl_ite_sum c f l, if_pos h]; omega
    · rw [if_neg h, foldl_ite_sum c f l, if_neg h]; omega

theorem getD_range_map (n : Nat) (f : Nat → Nat) (t : Nat) (ht : t < n) :
    ((List.range n).map f).getD t 0 = f t := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]

/-! ## Erasures -/

/-- One step of the recurrence, by target length. -/
def src (v : List Nat) (d s : Nat) : Nat :=
  if d < width then (if s ≤ d then v.getD (d - s) 0 else 0)
  else ((List.range (width + 1)).map fun d0 => if width ≤ d0 + s then v.getD d0 0 else 0).sum

def step (v : List Nat) : List Nat :=
  (List.range (width + 1)).map fun d =>
    15 * src v d 16 + 31 * src v d 8 + 63 * src v d 4

def erasV : Nat → List Nat
  | 0 => (List.range (width + 1)).map fun d => if d = 0 then 1 else 0
  | i + 1 => step (erasV i)

theorem erasV_length : ∀ i, (erasV i).length = width + 1
  | 0 => by simp [erasV]
  | i + 1 => by simp [erasV, step]

/-- One age's share of the recurrence. -/
theorem src_eq (v : List Nat) (d s : Nat) (hd : d < width + 1) (hs : 0 < s) :
    ((List.range (width + 1)).map fun d0 => if min width (d0 + s) = d then v.getD d0 0 else 0).sum = src v d s := by
  unfold src
  by_cases h : d < width
  · rw [if_pos h]
    have : ∀ d0 ∈ List.range (width + 1), (if min width (d0 + s) = d then v.getD d0 0 else 0) =
        (if d0 = d - s then (if s ≤ d then v.getD d0 0 else 0) else 0) := by
      intro d0 _
      by_cases h1 : d0 = d - s
      · by_cases h2 : s ≤ d
        · rw [if_pos h1, if_pos h2, if_pos (by simp only [width] at h ⊢; omega)]
        · rw [if_pos h1, if_neg h2, if_neg (by simp only [width] at h ⊢; omega)]
      · rw [if_neg h1, if_neg (by simp only [width] at h ⊢; omega)]
    rw [sum_map_congr this, sum_range_ite_eq]
    by_cases h2 : s ≤ d
    · rw [if_pos (by omega)]
    · rw [if_neg h2]; split <;> rfl
  · rw [if_neg h]
    apply sum_map_congr
    intro d0 _
    have : (min width (d0 + s) = d) = (width ≤ d0 + s) := by
      apply propext; simp only [width] at h hd ⊢; omega
    simp only [this]

theorem erasV_get : ∀ i, ∀ d < width + 1, (erasV i).getD d 0 = erasures i d
  | 0, d, hd => by
    simp only [erasV, erasures]
    rw [getD_range_map _ _ _ hd]
  | i + 1, d, hd => by
    rw [erasV, step, erasures, getD_range_map _ _ _ hd, foldl_add_sum]
    have hin : ∀ d0 ∈ List.range (width + 1),
        ([3, 4, 5].foldl (fun acc age =>
          if min width (d0 + 2 ^ (7 - age)) = d then acc + (2 ^ (age + 1) - 1) * erasures i d0 else acc) 0) =
        15 * (if min width (d0 + 16) = d then (erasV i).getD d0 0 else 0) +
        31 * (if min width (d0 + 8) = d then (erasV i).getD d0 0 else 0) +
        63 * (if min width (d0 + 4) = d then (erasV i).getD d0 0 else 0) := by
      intro d0 hd0
      rw [erasV_get i d0 (List.mem_range.mp hd0)]
      simp only [List.foldl_cons, List.foldl_nil, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
      by_cases h1 : min width (d0 + 16) = d <;> by_cases h2 : min width (d0 + 8) = d <;>
        by_cases h3 : min width (d0 + 4) = d <;> simp only [h1, h2, h3, if_true, if_false] <;> omega
    rw [Nat.zero_add, sum_map_congr hin, sum_add, sum_add, sum_mul_left, sum_mul_left, sum_mul_left,
      src_eq _ _ _ hd (by decide), src_eq _ _ _ hd (by decide), src_eq _ _ _ hd (by decide)]

/-! ## The erasure sum of a gap -/

/-- The weight of gap `g` in row `low`. -/
def wt (E : List Nat) (g low : Nat) : Nat :=
  if low = 0 then ((List.range 129).map fun d => if g ≤ d then E.getD d 0 else 0).sum
  else if low ≤ g ∧ g - low < 129 then E.getD (g - low) 0 else 0

theorem inner_eq (i g low A : Nat) :
    ((List.range 129).map fun d => if g - d = low then A * erasures i d else 0).sum = A * wt (erasV i) g low := by
  have hE : ∀ d ∈ List.range 129, (if g - d = low then A * erasures i d else 0) =
      A * (if g - d = low then (erasV i).getD d 0 else 0) := by
    intro d hd
    rw [erasV_get i d (List.mem_range.mp hd)]
    split <;> simp
  rw [sum_map_congr hE, sum_mul_left]
  apply congrArg (fun x => A * x)
  unfold wt
  by_cases h0 : low = 0
  · rw [if_pos h0]
    apply sum_map_congr
    intro d _
    have : (g - d = low) = (g ≤ d) := by apply propext; omega
    simp only [this]
  · rw [if_neg h0]
    have : ∀ d ∈ List.range 129, (if g - d = low then (erasV i).getD d 0 else 0) =
        if d = g - low then (if low ≤ g then (erasV i).getD d 0 else 0) else 0 := by
      intro d _
      by_cases h1 : d = g - low
      · by_cases h2 : low ≤ g
        · rw [if_pos (by omega), if_pos h1, if_pos h2]
        · rw [if_neg (by omega), if_pos h1, if_neg h2]
      · rw [if_neg (by omega), if_neg h1]
    rw [sum_map_congr this, sum_range_ite_eq]
    by_cases h2 : low ≤ g
    · by_cases h3 : g - low < 129
      · rw [if_pos h3, if_pos h2, if_pos ⟨h2, h3⟩]
      · rw [if_neg h3, if_neg (fun h => h3 h.2)]
    · simp [h2]

def wtVec (E : List Nat) (g : Nat) : List Nat := (List.range 129).map (wt E g)

/-! ## Gaps -/

/-- The agg values of size `m`, by gap. -/
def slice (eta' col m : Nat) : List Nat := ((aggVec eta' col).drop (m * 129)).take 129

theorem slice_length (eta' col m : Nat) (hm : m < 34) : (slice eta' col m).length = 129 := by
  simp [slice, aggVec_length, NI]; omega

theorem slice_get (eta' col m g : Nat) (hcol : col < 21) (hm : m < 34) (hg : g < 129) :
    (slice eta' col m).getD g 0 = agg m eta' g col := by
  rw [← aggVec_get eta' col m g hcol hm hg]
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hg, List.getElem?_drop]

/-- The sum over columns, nonzero exactly at the gaps. -/
def gsum (m eta' : Nat) : List Nat := vsum 129 (List.range 21) fun col => slice eta' col m

theorem fee_pos (a1 z1 : Nat) : 0 < fee a1 z1 := by
  unfold fee FAR NEAR
  exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))

theorem sum_ne_zero {l : List Nat} {f : Nat → Nat} : (l.map f).sum ≠ 0 ↔ ∃ x ∈ l, f x ≠ 0 := by
  rw [Ne, List.sum_eq_zero_iff_forall_eq_nat]
  simp

theorem any_eq (m eta' g : Nat) :
    ((List.range 7).any fun a1 => (List.range 7).any fun z1 => (List.range 3).any fun e =>
      eta a1 z1 == eta' && minimal m g a1 z1 e != 0) =
    (((List.range 21).map fun col => agg m eta' g col).sum != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨a1, ha1, z1, hz1, e, he, h1, h2⟩
    refine (sum_ne_zero).mpr ⟨7 * e + z1, List.mem_range.mpr (by omega), ?_⟩
    rw [agg_col _ _ _ _ (by omega)]
    refine (sum_ne_zero).mpr ⟨a1, List.mem_range.mpr ha1, ?_⟩
    have e1 : (7 * e + z1) % 7 = z1 := by omega
    have e2 : (7 * e + z1) / 7 = e := by omega
    rw [e1, e2, if_pos h1]
    exact Nat.mul_ne_zero h2 (Nat.pos_iff_ne_zero.mp (fee_pos _ _))
  · intro h
    obtain ⟨col, hc, hcol⟩ := (sum_ne_zero).mp h
    have hc := List.mem_range.mp hc
    rw [agg_col _ _ _ _ hc] at hcol
    obtain ⟨a1, ha1, hx⟩ := (sum_ne_zero).mp hcol
    have ha1 := List.mem_range.mp ha1
    by_cases he : eta a1 (col % 7) = eta'
    · rw [if_pos he] at hx
      exact ⟨a1, ha1, col % 7, Nat.mod_lt _ (by decide), col / 7, by omega, he,
        fun h0 => hx (by rw [h0, Nat.zero_mul])⟩
    · rw [if_neg he] at hx; exact absurd rfl hx

theorem gapHas_eq (m eta' g : Nat) (hm : m < 34) (hg : g < 129) :
    gapHas m eta' g = (!(m == 3 && g == 0) && ((gsum m eta').getD g 0 != 0)) := by
  have hs : ∀ col ∈ List.range 21, (slice eta' col m).getD g 0 = agg m eta' g col := by
    intro col hc
    exact slice_get _ _ _ _ (List.mem_range.mp hc) hm hg
  have hv : (gsum m eta').getD g 0 = ((List.range 21).map fun col => agg m eta' g col).sum := by
    unfold gsum
    rw [vsum_get _ _ _ (fun col => slice_length _ _ _ hm) _ hg, sum_map_congr hs]
  rw [hv]
  unfold gapHas
  rw [any_eq]

def gapListF (m eta' : Nat) : List Nat :=
  (List.range 129).filter fun g => !(m == 3 && g == 0) && ((gsum m eta').getD g 0 != 0)

theorem gapList_eq (m eta' : Nat) (hm : m < 34) : gapList m eta' = gapListF m eta' := by
  unfold gapList gapListF
  apply List.filter_congr
  intro g hg
  exact gapHas_eq m eta' g hm (List.mem_range.mp hg)

/-! ## Bins -/

/-- `bins i M eta low col` for `low = 0 … 128`. -/
def binsVec (i M eta' col : Nat) : List Nat :=
  if i ≤ M ∧ (!(gapListF M eta').isEmpty) = true then
    let E := erasV i
    let a := slice eta' col (M - i)
    let mg := (gapListF M eta').foldl max 0
    (List.range 129).map fun low => if low ≤ mg then
      ((List.range 129).map fun g => if i ≤ g then a.getD g 0 * wt E g low else 0).sum else 0
  else List.replicate 129 0

theorem binsVec_get (i M eta' low col : Nat) (hM : M < 34) (hcol : col < 21) (hlow : low < 129) :
    bins i M eta' low col = (binsVec i M eta' col).getD low 0 := by
  unfold bins binsVec keyIn maxGap
  rw [gapList_eq M eta' hM]
  by_cases h : i ≤ M ∧ (!(gapListF M eta').isEmpty) = true
  · rw [if_pos h]
    dsimp only
    rw [getD_range_map _ _ _ hlow]
    by_cases hl : low ≤ (gapListF M eta').foldl max 0
    · rw [if_pos ⟨h.1, h.2, hl⟩, if_pos hl]
      apply sum_map_congr
      intro g hg
      have hg := List.mem_range.mp hg
      split
      · rw [inner_eq, slice_get _ _ _ _ hcol (by omega) hg]
      · rfl
    · rw [if_neg (fun h' => hl h'.2.2), if_neg hl]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hlow]
    rfl

/-! ## A sparse evaluation -/

/-- The weight vectors of every gap, for `erasures i`. -/
def wtTab (i : Nat) : List (List Nat) := (List.range 129).map (wtVec (erasV i))

/-- The gaps `g ≥ i` with a nonzero agg value, with that value. -/
def pairs (i : Nat) (a : List Nat) : List (Nat × Nat) :=
  ((List.range 129).zip a).filter fun p => decide (i ≤ p.1) && p.2 != 0

/-- Vector sum over any list. -/
def vsumA {α : Type} (n : Nat) (l : List α) (f : α → List Nat) : List Nat :=
  l.foldl (fun acc x => vadd acc (f x)) (List.replicate n 0)

theorem vsumA_spec {α : Type} (n : Nat) (f : α → List Nat) (hf : ∀ x, (f x).length = n) : ∀ (l : List α) (acc : List Nat),
    acc.length = n → (l.foldl (fun acc x => vadd acc (f x)) acc).length = n ∧
      ∀ t < n, (l.foldl (fun acc x => vadd acc (f x)) acc).getD t 0 = acc.getD t 0 + (l.map fun x => (f x).getD t 0).sum := by
  intro l
  induction l with
  | nil => intro acc h; simp [h]
  | cons x l ih =>
    intro acc h
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hl : (vadd acc (f x)).length = n := by rw [vadd_length, h, hf]; simp
    obtain ⟨h1, h2⟩ := ih _ hl
    refine ⟨h1, fun t ht => ?_⟩
    rw [h2 t ht, vadd_get _ _ _ (by omega) (by rw [hf]; exact ht)]
    omega

theorem vsumA_get {α : Type} (n : Nat) (l : List α) (f : α → List Nat) (hf : ∀ x, (f x).length = n) (t : Nat) (ht : t < n) :
    (vsumA n l f).getD t 0 = (l.map fun x => (f x).getD t 0).sum := by
  unfold vsumA
  rw [((vsumA_spec n f hf l _ (by simp)).2 t ht)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, ht]

theorem vsumA_length {α : Type} (n : Nat) (l : List α) (f : α → List Nat) (hf : ∀ x, (f x).length = n) :
    (vsumA n l f).length = n :=
  (vsumA_spec n f hf l _ (by simp)).1

def binsVec2 (i M eta' col : Nat) : List Nat :=
  if i ≤ M ∧ (!(gapListF M eta').isEmpty) = true then
    let W := wtTab i
    let mg := (gapListF M eta').foldl max 0
    let v := vsumA 129 (pairs i (slice eta' col (M - i))) fun p =>
      if p.1 < 129 then vscale p.2 (W.getD p.1 []) else List.replicate 129 0
    List.zipWith (fun low x => if low ≤ mg then x else 0) (List.range 129) v
  else List.replicate 129 0

theorem wtTab_get (i g : Nat) (hg : g < 129) : (wtTab i).getD g [] = wtVec (erasV i) g := by
  simp [wtTab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]

theorem wtVec_length (E : List Nat) (g : Nat) : (wtVec E g).length = 129 := by simp [wtVec]

theorem zip_range (a : List Nat) (ha : a.length = 129) :
    (List.range 129).zip a = (List.range 129).map fun g => (g, a.getD g 0) := by
  apply List.ext_getElem (by simp [ha])
  intro n h1 h2
  simp [List.getElem_zip, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < a.length by simp at h1; omega)]

theorem zipWith_range_get (f : Nat → Nat → Nat) (v : List Nat) (n low : Nat) (hv : v.length = n) (hl : low < n) :
    (List.zipWith f (List.range n) v).getD low 0 = f low (v.getD low 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_range hl,
    List.getElem?_eq_getElem (show low < v.length by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show low < v.length by omega)]
  rfl

theorem sum_filter {α : Type} (q : α → Bool) (F : α → Nat) : ∀ l : List α,
    ((l.filter q).map F).sum = (l.map fun x => if q x then F x else 0).sum
  | [] => rfl
  | x :: l => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : q x
    · simp [h, sum_filter q F l]
    · simp [h, sum_filter q F l]

theorem binsVec2_get (i M eta' col low : Nat) (hM : M < 34) (hlow : low < 129) :
    (binsVec2 i M eta' col).getD low 0 = (binsVec i M eta' col).getD low 0 := by
  unfold binsVec2 binsVec
  split
  · rename_i h
    dsimp only
    have hlen : ∀ p : Nat × Nat, (if p.1 < 129 then vscale p.2 ((wtTab i).getD p.1 []) else List.replicate 129 0).length = 129 := by
      intro p; split
      · rw [vscale_length, wtTab_get _ _ (by assumption), wtVec_length]
      · simp
    rw [getD_range_map _ _ _ hlow, zipWith_range_get _ _ _ _ (vsumA_length _ _ _ hlen) hlow,
      vsumA_get 129 _ _ hlen low hlow]
    split
    · unfold pairs
      rw [zip_range _ (slice_length _ _ _ (by omega)), sum_filter, List.map_map]
      apply sum_map_congr
      intro g hg
      have hg := List.mem_range.mp hg
      show (if (decide (i ≤ g) && ((slice eta' col (M - i)).getD g 0 != 0)) = true then
          (if g < 129 then vscale ((slice eta' col (M - i)).getD g 0) ((wtTab i).getD g []) else List.replicate 129 0).getD low 0
          else 0) = _
      rw [if_pos hg, vscale_get, wtTab_get _ _ hg]
      unfold wtVec
      rw [getD_range_map _ _ _ hlow]
      by_cases h1 : i ≤ g
      · rw [if_pos h1]
        by_cases h2 : (slice eta' col (M - i)).getD g 0 = 0
        · have : (decide (i ≤ g) && ((slice eta' col (M - i)).getD g 0 != 0)) = false := by
            rw [List.getD_eq_getElem?_getD] at h2; simp [h2]
          rw [this, h2, Nat.zero_mul]
          rfl
        · have : (decide (i ≤ g) && ((slice eta' col (M - i)).getD g 0 != 0)) = true := by
            rw [List.getD_eq_getElem?_getD] at h2; simp [h1, h2]
          rw [this, if_pos rfl]
      · have : (decide (i ≤ g) && ((slice eta' col (M - i)).getD g 0 != 0)) = false := by simp [h1]
        rw [this, if_neg h1]
        rfl
    · rfl
  · rfl

end Uniform2752InteriorBandSieveBinsFast
