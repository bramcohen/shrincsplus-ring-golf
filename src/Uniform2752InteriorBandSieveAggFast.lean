import Uniform2752InteriorBandSieveBinsRef
import Uniform2752InteriorBandSieveMinimalLookup

/-!
`agg` (minimal times fee by size, missing endpoints, gap and column) as dense
vectors. `aggVec eta col` lists `agg m eta g col` at index `m·129 + g` for
`m < 34`; `aggVec_get` proves it. Sizes `m ≥ 34` have no chains
(`minimal_big`).
-/

namespace Uniform2752InteriorBandSieveAggFast
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse
open Uniform2752InteriorBandSieveMinimalLookup

def NI : Nat := 4386

theorem tab_bound : ∀ z1 < 7, ∀ a1 < 7, ∀ e < 3, WF NI (minTab z1 a1 e) = true := by
  decide +kernel

/-! ## Sums -/

theorem sum_range_ite_eq (k : Nat) (f : Nat → Nat) : ∀ n,
    ((List.range n).map fun x => if x = k then f x else 0).sum = if k < n then f k else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_eq k f n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : k < n
    · have h1 : ¬ n = k := by omega
      have h2 : k < n + 1 := by omega
      simp [h, h1, h2]
    · by_cases h2 : n = k
      · subst h2; simp
      · have h3 : ¬ k < n + 1 := by omega
        simp [h, h2, h3]

theorem sum_map_congr {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem sum_mul_left (c : Nat) (l : List Nat) (f : Nat → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-! ## Dense vectors from sparse tables -/

/-- Dense form of a table, index `r - 1` first. -/
def fillD : Nat → List (Nat × Nat) → List Nat
  | 0, _ => []
  | r + 1, [] => 0 :: fillD r []
  | r + 1, (i, c) :: T => if i = r then c :: fillD r T else 0 :: fillD r ((i, c) :: T)

theorem fillD_length : ∀ r T, (fillD r T).length = r
  | 0, _ => rfl
  | r + 1, [] => by simp [fillD, fillD_length r []]
  | r + 1, (i, c) :: T => by
    simp only [fillD]
    split <;> simp [fillD_length r]

theorem fillD_get : ∀ r T, WF r T = true → ∀ k < r, (fillD r T).getD k 0 = lookT (r - 1 - k) T
  | 0, _ => fun _ k hk => absurd hk (Nat.not_lt_zero _)
  | r + 1, [] => fun _ k hk => by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [fillD, List.getD_cons_succ]
      rw [fillD_get r [] rfl k (by omega)]
      rfl
  | r + 1, (i, c) :: T => fun h k hk => by
    obtain ⟨h1, h2, h3⟩ := WF_cons h
    simp only [fillD]
    by_cases hi : i = r
    · subst hi
      rw [if_pos rfl]
      cases k with
      | zero => simp [lookT]
      | succ k =>
        rw [List.getD_cons_succ, fillD_get i T h3 k (by omega)]
        simp only [lookT]
        rw [if_neg (by omega)]
        congr 1
        omega
    · rw [if_neg hi]
      have hW : WF r ((i, c) :: T) = true := by
        simp only [WF, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, h2⟩, h3⟩
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.sub_zero, Nat.add_sub_cancel]
        exact (lookT_of_lt r r _ hW (Nat.le_refl _)).symm
      | succ k =>
        rw [List.getD_cons_succ, fillD_get r _ hW k (by omega)]
        congr 1
        omega

theorem getD_reverse (l : List Nat) (t : Nat) (ht : t < l.length) :
    l.reverse.getD t 0 = l.getD (l.length - 1 - t) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse ht]

/-- Dense form of a table, index 0 first. -/
def dense (T : List (Nat × Nat)) : List Nat := (fillD NI T).reverse

theorem dense_get (T : List (Nat × Nat)) (hT : WF NI T = true) (t : Nat) (ht : t < NI) :
    (dense T).getD t 0 = lookT t T := by
  unfold dense
  rw [getD_reverse _ _ (by rw [fillD_length]; exact ht), fillD_length, fillD_get NI T hT _ (by omega)]
  congr 1
  omega

theorem dense_length (T : List (Nat × Nat)) : (dense T).length = NI := by
  simp [dense, fillD_length]

/-! ## Sums of vectors -/

def vadd (a b : List Nat) : List Nat := List.zipWith (· + ·) a b

def vscale (c : Nat) (a : List Nat) : List Nat := a.map (c * ·)

theorem vadd_get (a b : List Nat) (t : Nat) (ha : t < a.length) (hb : t < b.length) :
    (vadd a b).getD t 0 = a.getD t 0 + b.getD t 0 := by
  simp only [vadd, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  rfl

theorem vadd_length (a b : List Nat) : (vadd a b).length = min a.length b.length := by
  simp [vadd]

theorem vscale_get (c : Nat) (a : List Nat) (t : Nat) : (vscale c a).getD t 0 = c * a.getD t 0 := by
  simp only [vscale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[t]? <;> simp

theorem vscale_length (c : Nat) (a : List Nat) : (vscale c a).length = a.length := by
  simp [vscale]

/-- The sum of `f x` over `l`, as vectors of length `n`. -/
def vsum (n : Nat) (l : List Nat) (f : Nat → List Nat) : List Nat :=
  l.foldl (fun acc x => vadd acc (f x)) (List.replicate n 0)

theorem vsum_spec (n : Nat) (f : Nat → List Nat) (hf : ∀ x, (f x).length = n) : ∀ (l : List Nat) (acc : List Nat),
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

theorem vsum_get (n : Nat) (l : List Nat) (f : Nat → List Nat) (hf : ∀ x, (f x).length = n) (t : Nat) (ht : t < n) :
    (vsum n l f).getD t 0 = (l.map fun x => (f x).getD t 0).sum := by
  unfold vsum
  rw [((vsum_spec n f hf l _ (by simp)).2 t ht)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, ht]

theorem vsum_length (n : Nat) (l : List Nat) (f : Nat → List Nat) (hf : ∀ x, (f x).length = n) :
    (vsum n l f).length = n :=
  (vsum_spec n f hf l _ (by simp)).1

/-! ## agg -/

/-- Sizes from 34 on have no chains. -/
theorem minimal_big {m g a1 z1 e : Nat} (hm : 34 ≤ m) : minimal m g a1 z1 e = 0 := by
  rw [minimal_fast]
  unfold minFast
  split
  · rename_i h
    exact lookT_of_lt _ NI _ (tab_bound z1 (by omega) a1 (by omega) e (by omega)) (by simp only [NI]; omega)
  · rfl

/-- `agg` collapses to its column's last and least ages. -/
theorem agg_col (m eta' g col : Nat) (hcol : col < 21) :
    agg m eta' g col = ((List.range 7).map fun a1 =>
      if eta a1 (col % 7) = eta' then minimal m g a1 (col % 7) (col / 7) * fee a1 (col % 7) else 0).sum := by
  unfold agg boxSum
  dsimp only
  apply sum_map_congr
  intro a1 _
  have hz : col % 7 < 7 := Nat.mod_lt _ (by decide)
  have he : col / 7 < 3 := by omega
  let F : Nat → Nat := fun z1 => if eta a1 z1 = eta' then minimal m g a1 z1 (col / 7) * fee a1 z1 else 0
  have hF : F (col % 7) = ((List.range 7).map fun z1 => if z1 = col % 7 then F z1 else 0).sum := by
    rw [sum_range_ite_eq, if_pos hz]
  show _ = F (col % 7)
  rw [hF]
  apply sum_map_congr
  intro z1 hz1
  have hz7 := List.mem_range.mp hz1
  by_cases hzz : z1 = col % 7
  · rw [if_pos hzz]
    subst hzz
    let G : Nat → Nat := fun e => if eta a1 (col % 7) = eta' then minimal m g a1 (col % 7) e * fee a1 (col % 7) else 0
    have hG : F (col % 7) = G (col / 7) := rfl
    have hG2 : G (col / 7) = ((List.range 3).map fun e => if e = col / 7 then G e else 0).sum := by
      rw [sum_range_ite_eq, if_pos he]
    rw [hG, hG2]
    apply sum_map_congr
    intro e _
    by_cases he2 : e = col / 7
    · subst he2
      rw [if_pos rfl]
      dsimp only [G]
      by_cases ha : eta a1 (col % 7) = eta'
      · rw [if_pos ⟨ha, by omega⟩, if_pos ha]
      · rw [if_neg (fun h => ha h.1), if_neg ha]
    · rw [if_neg he2, if_neg (fun h => he2 (by omega))]
  · rw [if_neg hzz]
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    rw [if_neg (fun h => hzz (by omega))]

/-- The dense agg vector of `(eta, col)`. -/
def aggVec (eta' col : Nat) : List Nat :=
  vsum NI (List.range 7) fun a1 =>
    if eta a1 (col % 7) = eta' then vscale (fee a1 (col % 7)) (dense (minTab (col % 7) a1 (col / 7)))
    else List.replicate NI 0

theorem aggVec_length (eta' col : Nat) : (aggVec eta' col).length = NI := by
  apply vsum_length
  intro a1
  split
  · rw [vscale_length, dense_length]
  · simp

theorem aggVec_get (eta' col m g : Nat) (hcol : col < 21) (hm : m < 34) (hg : g < 129) :
    (aggVec eta' col).getD (m * 129 + g) 0 = agg m eta' g col := by
  have hz : col % 7 < 7 := Nat.mod_lt _ (by decide)
  have he : col / 7 < 3 := by omega
  unfold aggVec
  rw [vsum_get NI _ _ (fun a1 => by split <;> simp [vscale_length, dense_length]) _ (by simp only [NI]; omega),
    agg_col _ _ _ _ hcol]
  apply sum_map_congr
  intro a1 ha1
  have ha1 := List.mem_range.mp ha1
  split
  · rw [vscale_get, dense_get _ (tab_bound _ hz a1 ha1 _ he) _ (by simp only [NI]; omega)]
    rw [minimal_fast]
    unfold minFast
    rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, Nat.mul_comm]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

end Uniform2752InteriorBandSieveAggFast
