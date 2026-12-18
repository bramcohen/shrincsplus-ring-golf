import Uniform2754WorkerProfileCoef
import Uniform2754WorkerPriceBridge
import Uniform2754HighEndpointProfileRow
/-! CH34 (amine-s1): the per-profile mass table fits under the review's rows (`ProfileFits`).

`Uniform2754WorkerProfileFitAll` states `Link.ProfileFits` for the projected cells of CH28
(`PriceBridge.proj`, `PriceBridge.T`, `PriceBridge.M`) and a `mass` read from a table of
per-profile masses, rounded up to multiples of `2^-80`.  Arithmetic only: the claim
`CensusMass` (that the generator's masses bound the true census) is Dan's. -/
namespace Uniform2754.ProfileFit
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link

/-- One cell's masses: key `(width index, load, date t = j + 1)` and entries
`(recent, high, mid, numerator)` meaning mass `numerator / 2^80`; absent profiles have mass 0. -/
structure MRow where
  idx : ℕ
  q : ℕ
  t : ℕ
  entries : List (ℕ × ℕ × ℕ × ℕ)

def conv (e : ℕ × ℕ × ℕ × ℕ) : Profile × ℕ := (⟨e.1, e.2.1, e.2.2.1⟩, e.2.2.2)

def entriesOf (rows : List MRow) (k n j : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((rows.find? fun r => decide (r.idx = k ∧ r.q = n ∧ r.t = j + 1)).map MRow.entries).getD []

/-- The mass table: the sum of the entries naming the profile, over `2^80`. -/
def massFn (rows : List MRow) (k : Fin 3) (n j : ℕ) (p : Profile) : ℚ :=
  (((entriesOf rows k.val n j).map conv).map fun e => if e.1 = p then (e.2 : ℚ) else 0).sum / 2 ^ 80

/-- `∑ numerator * C d` over the entries, `C d = 2048^d * coeff`, as a natural number. -/
def acc (es : List (ℕ × ℕ × ℕ × ℕ)) (n d : ℕ) : ℕ :=
  (es.map fun e => e.2.2.2 * (crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).getD d 0).sum

/-- Entrywise sum of two rows of equal length. -/
def vadd (a b : List ℕ) : List ℕ := List.zipWith (· + ·) a b

/-- The same sums for every `d` at once: each entry's row `crow` is computed once. -/
def accVec (es : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) : List ℕ :=
  es.foldr (fun e v => vadd ((crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).map (e.2.2.2 * ·)) v)
    (List.replicate (n + 1) 0)

theorem accVec_cons (e : ℕ × ℕ × ℕ × ℕ) (es : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) :
    accVec (e :: es) n =
      vadd ((crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).map (e.2.2.2 * ·)) (accVec es n) := rfl

theorem vadd_length (a b : List ℕ) : (vadd a b).length = min a.length b.length := by
  simp [vadd]

theorem vadd_getD (a b : List ℕ) (d : ℕ) (ha : d < a.length) (hb : d < b.length) :
    (vadd a b).getD d 0 = a.getD d 0 + b.getD d 0 := by
  induction a generalizing b d with
  | nil => simp at ha
  | cons x a ih =>
    cases b with
    | nil => simp at hb
    | cons y b =>
      cases d with
      | zero => simp [vadd]
      | succ d =>
        simp only [vadd, List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih b d (by simpa using ha) (by simpa using hb)

theorem accVec_length (es : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) : (accVec es n).length = n + 1 := by
  induction es with
  | nil => simp [accVec]
  | cons e es ih =>
    rw [accVec_cons, vadd_length, ih]
    simp [crow_length]

theorem accVec_getD (es : List (ℕ × ℕ × ℕ × ℕ)) (n d : ℕ) (hd : d ≤ n) :
    (accVec es n).getD d 0 = acc es n d := by
  induction es with
  | nil => simp [accVec, acc]
  | cons e es ih =>
    have hl := accVec_length es n
    have h1 : d < ((crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).map (e.2.2.2 * ·)).length := by
      simp [crow_length]; omega
    have h2 : d < (accVec es n).length := by omega
    rw [accVec_cons, vadd_getD _ _ d h1 h2, ih]
    have hd' : d < (crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).length := by rw [crow_length]; omega
    have hm : ((crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).map (e.2.2.2 * ·)).getD d 0 =
        e.2.2.2 * (crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).getD d 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hd']
    rw [hm]
    simp [acc]

/-- Check a function at every position of a list, starting from index `s`. -/
def allIdx (f : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, v :: vs => f d v && allIdx f (d + 1) vs

theorem allIdx_spec (f : ℕ → ℕ → Bool) (l : List ℕ) : ∀ (s : ℕ), allIdx f s l = true →
    ∀ j, j < l.length → f (s + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro s _ j hj; simp at hj
  | cons v vs ih =>
    intro s h j hj
    simp only [allIdx, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih (s + 1) h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem mem_grid {n : ℕ} {p : Profile} : p ∈ grid n ↔ p.recent ≤ n ∧ p.high < 4 ∧ p.mid < 2 := by
  unfold grid
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
    exact ⟨by simpa using Nat.lt_succ_iff.mp ha, hb, hc⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(p.recent, p.high, p.mid), ⟨by omega, h2, h3⟩, rfl⟩

theorem sum_swap (S : Finset Profile) (g : Profile → ℚ) (L : List (Profile × ℕ)) :
    ∑ p ∈ S, ((L.map fun e => if e.1 = p then (e.2 : ℚ) else 0).sum) * g p =
      (L.map fun e => if e.1 ∈ S then (e.2 : ℚ) * g e.1 else 0).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]

theorem list_sum_coeff (n d : ℕ) (hd : d ≤ n) (es : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≤ n ∧ e.2.1 < 4 ∧ e.2.2.1 < 2) :
    (((es.map conv).map fun e => if e.1 ∈ grid n then (e.2 : ℚ) * e.1.coeff n d else 0).sum) =
      (acc es n d : ℚ) / 2048 ^ d := by
  induction es with
  | nil => simp [acc]
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hg : (conv e).1 ∈ grid n := mem_grid.mpr he
    simp only [List.map_cons, List.sum_cons, hg, if_true, ih']
    have hs : (((crow ⟨e.1, e.2.1, e.2.2.1⟩ n n).getD d 0 : ℕ) : ℚ) =
        (conv e).1.coeff n d * 2048 ^ d := crow_spec _ n n d hd
    unfold acc
    simp only [List.map_cons, List.sum_cons]
    push_cast
    rw [hs]
    have h2048 : (2048 : ℚ) ^ d ≠ 0 := by positivity
    field_simp
    simp only [conv]
    ring

/-- With no extra scale, the total over the grid is the entry sum over `2^80 * 2048^d`. -/
theorem total_div_two (rows : List MRow) (k : Fin 3) (n j d : ℕ) (hd : d ≤ n)
    (hk : degreeScale k.val (j + 1) = 1)
    (hg : ∀ e ∈ entriesOf rows k.val n j, e.1 ≤ n ∧ e.2.1 < 4 ∧ e.2.2.1 < 2) :
    total (grid n) (massFn rows k n j) k n j d / 2 =
      (acc (entriesOf rows k.val n j) n d : ℚ) / (2 ^ 80 * 2048 ^ d) := by
  unfold total
  rw [Finset.sum_div]
  have step : ∀ p ∈ grid n, massFn rows k n j p * (2 * p.quote k n j d) / 2 =
      (((entriesOf rows k.val n j).map conv).map
        fun e => if e.1 = p then (e.2 : ℚ) else 0).sum * p.coeff n d / 2 ^ 80 := by
    intro p _
    unfold Profile.quote massFn
    rw [hk, one_pow, mul_one]
    ring
  rw [Finset.sum_congr rfl step, ← Finset.sum_div,
    sum_swap (grid n) (fun p => p.coeff n d), list_sum_coeff n d hd _ hg]
  have h2048 : (2048 : ℚ) ^ d ≠ 0 := by positivity
  field_simp

theorem degreeScale_one (k : Fin 3) (t : ℕ) (h1 : 27 ≤ t) (h2 : t ≤ 36) :
    degreeScale k.val t = 1 := by
  have all : ∀ a : Fin 3, ∀ b : Fin 10, degreeScale a.val (27 + b.val) = 1 := by decide +kernel
  have := all k ⟨t - 27, by omega⟩
  rwa [show 27 + (t - 27) = t by omega] at this

def kOf (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The decidable check of one CH28 row against a list of mass entries. -/
def checkEntries (r : PriceTable.Row) (es : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  es.all (fun e => decide (e.1 ≤ r.q ∧ e.2.1 < 4 ∧ e.2.2.1 < 2)) &&
  allIdx (fun d v => decide (cellWeight (kOf r.idx) (r.q - 1) (r.t - 1) *
      ((v : ℚ) / (2 ^ 80 * 2048 ^ d)) ≤ r.target * r.moment d)) 0 (accVec es r.q)

/-- A mass row is checked against the CH28 row with the same key. -/
def checkM (mr : MRow) : Bool :=
  match PriceBridge.lookup (kOf mr.idx) mr.q (mr.t - 1) with
  | none => false
  | some r => checkEntries r mr.entries

theorem fits_of_check (rows : List MRow) (r : PriceTable.Row) (hc : PriceTable.check r = true)
    (h : checkEntries r (entriesOf rows r.idx r.q (r.t - 1)) = true) (d : ℕ) (hd : d ≤ r.q) :
    cellWeight (kOf r.idx) (r.q - 1) (r.t - 1) *
      (total (grid r.q) (massFn rows (kOf r.idx) r.q (r.t - 1)) (kOf r.idx) r.q (r.t - 1) d / 2) ≤
        r.target * r.moment d := by
  simp only [PriceTable.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hi, _, _, hl, hu, _⟩, _⟩ := hc
  simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hg, hall⟩ := h
  have hd1 := allIdx_spec _ _ 0 hall d (by rw [accVec_length]; omega)
  rw [accVec_getD _ _ _ hd, Nat.zero_add] at hd1
  simp only [decide_eq_true_eq] at hd1
  have hidx : (kOf r.idx).val = r.idx := Nat.mod_eq_of_lt hi
  have hscale : degreeScale (kOf r.idx).val (r.t - 1 + 1) = 1 := by
    rw [show r.t - 1 + 1 = r.t by omega]
    exact degreeScale_one _ _ hl hu
  rw [total_div_two rows (kOf r.idx) r.q (r.t - 1) d hd hscale (by rw [hidx]; exact hg), hidx]
  exact hd1

/-- `ProfileFits` from the batches: every CH28 row has a mass row, and every mass row checks. -/
theorem profileFits (rows : List MRow)
    (hcov : PriceTable.rows.all (fun r =>
      (rows.find? fun m => decide (m.idx = r.idx ∧ m.q = r.q ∧ m.t = r.t)).isSome) = true)
    (hall : rows.all checkM = true) :
    ProfileFits PriceBridge.proj PriceBridge.T PriceBridge.M (massFn rows) := by
  intro k e j m _ hp d hd
  obtain ⟨r, hr, _⟩ := hp
  obtain ⟨hmem, hidx, hq, ht⟩ := PriceBridge.lookup_spec hr
  have hc := List.all_eq_true.mp PriceTable.checked r hmem
  have hcov' := List.all_eq_true.mp hcov r hmem
  obtain ⟨mr, hmr⟩ := Option.isSome_iff_exists.mp hcov'
  have hmrmem := List.mem_of_find?_eq_some hmr
  have hpred : mr.idx = r.idx ∧ mr.q = r.q ∧ mr.t = r.t := by
    have := List.find?_some hmr
    simpa using this
  have hcm := List.all_eq_true.mp hall mr hmrmem
  have hk : kOf r.idx = k := Fin.ext (by rw [hidx]; exact Nat.mod_eq_of_lt k.isLt)
  have hkm : kOf mr.idx = k := by rw [hpred.1]; exact hk
  have hT : PriceBridge.T k (e + 1) j = r.target := by simp [PriceBridge.T, hr]
  have hM : PriceBridge.M k (e + 1) j d = r.moment d := by simp [PriceBridge.M, hr]
  have hlook : PriceBridge.lookup (kOf mr.idx) mr.q (mr.t - 1) = some r := by
    rw [hkm, hpred.2.1, hpred.2.2, ht, hq]; exact hr
  have hes : entriesOf rows r.idx r.q (r.t - 1) = mr.entries := by
    unfold entriesOf
    have : (rows.find? fun m => decide (m.idx = r.idx ∧ m.q = r.q ∧ m.t = r.t - 1 + 1)) = some mr := by
      rw [show r.t - 1 + 1 = r.t by omega]; exact hmr
    rw [this]; rfl
  have hcheck : checkEntries r (entriesOf rows r.idx r.q (r.t - 1)) = true := by
    rw [hes]
    simp only [checkM, hlook] at hcm
    exact hcm
  have key := fits_of_check rows r hc hcheck d (by omega)
  rw [hk, show r.q - 1 = e by omega, show r.t - 1 = j by omega, hq] at key
  rw [hT, hM]
  exact key

#print axioms profileFits
end Uniform2754.ProfileFit
