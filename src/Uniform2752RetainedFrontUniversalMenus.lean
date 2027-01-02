import Uniform2752RetainedFrontMenuBridge

/-!
`C5+.1b`: `q`-independent `UniversalRawMenus`.
Scatters the `352,211` `(BinKey × Profile)` deletion records ONCE across all `21` columns
(in `3` universal shard files of `7` columns each, `85 → 3` shards, `-94.1%` scattered records),
and projects to any load `q`'s `caps` in memory via `projectRows` / `menuTableOf`.
-/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef
open Uniform2752FrontMenu
open Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveProfileA
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A `q`-independent grouped menu row: deduplicated `List Profile` key + combined weight. -/
abbrev UnivRow := List Profile × Nat

def addUnivRow (x : UnivRow) : List UnivRow → List UnivRow
  | [] => [x]
  | y :: ys => if y.1 == x.1 then (y.1, y.2 + x.2) :: ys else y :: addUnivRow x ys

def mergeUnivRows : List UnivRow → List UnivRow → List UnivRow
  | [], acc => acc
  | x :: xs, acc => mergeUnivRows xs (addUnivRow x acc)

def rawProfiles (E : List (BinKey × Profile)) (k : BinKey) : List Profile :=
  dedup ((E.filter fun e => e.1 == k).map Prod.snd)

def leafUniv (m : Nat) (E : List (BinKey × Profile)) : List UnivRow :=
  mergeUnivRows (((keysOf E).filter fun k => k.2.1.length == m).map fun k =>
    (rawProfiles E k, k.2.2.2.2 * k.2.2.1)) []

def routedUniv (m : Nat) : Nat → List (Nat × BinKey × Profile) → List UnivRow
  | 0, es => leafUniv m (es.map Prod.snd)
  | _ + 1, [] => []
  | n + 1, e :: es =>
    let out := scatterTR n (e :: es) [] []
    mergeUnivRows (routedUniv m n out.1) (routedUniv m n out.2)

/-- Project a `q`-independent `List Profile` to a load-`q` `Menu` using `caps`. -/
def projectMenu (caps : List Nat) (ps : List Profile) : Menu :=
  dedup (ps.map fun x => (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))

/-- Project a list of `UnivRow`s to merged `Row`s for load `q`'s `caps`. -/
def projectRows (caps : List Nat) (U : List UnivRow) : List Row :=
  mergeRows (U.map fun r => (projectMenu caps r.1, r.2)) []

private theorem projectRows_addUnivRow (f : Menu → Nat) (caps : List Nat) (x : UnivRow) :
    ∀ (U : List UnivRow),
      total f (projectRows caps (addUnivRow x U)) =
        f (projectMenu caps x.1) * x.2 + total f (projectRows caps U)
  | [] => by
    simp only [addUnivRow, projectRows, List.map_cons, List.map_nil, mergeRows, addRow,
      total, List.sum_cons, List.sum_nil, Nat.add_zero]
  | y :: ys => by
    simp only [addUnivRow]
    by_cases h : (y.1 == x.1) = true
    · rw [if_pos h]
      have heq : y.1 = x.1 := beq_iff_eq.mp h
      simp only [projectRows, List.map_cons, mergeRows]
      rw [mergeRows_total, mergeRows_total, add_total, add_total]
      simp only [total, List.map_nil, List.sum_nil, Nat.add_zero, heq, Nat.mul_add]
      omega
    · rw [if_neg h]
      simp only [projectRows, List.map_cons, mergeRows]
      rw [mergeRows_total, add_total]
      have ih := projectRows_addUnivRow f caps x ys
      simp only [projectRows] at ih
      rw [ih, mergeRows_total, add_total]
      simp only [total, List.map_nil, List.sum_nil, Nat.add_zero]
      omega

private theorem projectRows_mergeUnivRows (f : Menu → Nat) (caps : List Nat) :
    ∀ (A B : List UnivRow),
      total f (projectRows caps (mergeUnivRows A B)) =
        total f (projectRows caps A) + total f (projectRows caps B)
  | [], B => by simp [mergeUnivRows, projectRows, mergeRows, total]
  | x :: xs, B => by
    rw [mergeUnivRows, projectRows_mergeUnivRows f caps xs (addUnivRow x B),
      projectRows_addUnivRow f caps x B]
    have hcons : total f (projectRows caps (x :: xs)) =
        f (projectMenu caps x.1) * x.2 + total f (projectRows caps xs) := by
      simp only [projectRows, List.map_cons, mergeRows]
      rw [mergeRows_total, add_total]
      simp only [total, List.map_nil, List.sum_nil, Nat.add_zero]
      omega
    rw [hcons]
    omega

theorem projectRows_leafUniv_total (q r : Nat) (caps : List Nat) (m h : Nat) (hmh : m ≤ h)
    (E : List (BinKey × Profile)) :
    total (value q r m (h - m)) (projectRows caps (leafUniv m E)) =
      bucketSum E (rawG q r caps m h) := by
  unfold leafUniv bucketSum
  rw [projectRows_mergeUnivRows]
  have hnil : total (value q r m (h - m)) (projectRows caps []) = 0 := rfl
  rw [hnil, Nat.add_zero]
  unfold projectRows
  rw [mergeRows_total]
  have hnil2 : total (value q r m (h - m)) [] = 0 := rfl
  rw [hnil2, Nat.add_zero]
  unfold total
  rw [List.map_map, List.map_map, sum_filter_eq]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_def, rawG, value, if_pos hmh]
  by_cases hk : (k.2.1.length == m) = true
  · rw [if_pos hk, if_pos hk]
    unfold projectMenu rawProfiles
    refine mxOf_congr q r m _ _ (fun z => ?_) (h - m)
    rw [mem_dedup]
    simp only [List.mem_map, mem_dedup]
  · rw [if_neg hk, if_neg hk]

theorem projectRows_routedUniv_total (q r : Nat) (caps : List Nat) (m h : Nat) (hmh : m ≤ h) :
    ∀ (n : Nat) (es : List (Nat × BinKey × Profile)),
      total (value q r m (h - m)) (projectRows caps (routedUniv m n es)) =
        routed (rawG q r caps m h) n es
  | 0, es => by
    rw [routedUniv, routed, projectRows_leafUniv_total q r caps m h hmh]
  | _ + 1, [] => rfl
  | n + 1, e :: es => by
    simp only [routedUniv, routed, scatterTR_eq]
    rw [projectRows_mergeUnivRows,
      projectRows_routedUniv_total q r caps m h hmh n (scatter n (e :: es)).1,
      projectRows_routedUniv_total q r caps m h hmh n (scatter n (e :: es)).2]

/-- Exact bridge theorem (`C5+.1b`): `extraRef` for ANY load `q` equals `total` over
`projectRows caps` of the `q`-independent `routedUniv` table. -/
theorem extraRef_eq_projectRows (q r : Nat) (caps : List Nat) (m h col : Nat) :
    extraRef q r caps m h col =
      if m ≤ h then
        total (value q r m (h - m))
          (projectRows caps (routedUniv m 14 ((stream col).map (tag keyCode))))
      else 0 := by
  by_cases hmh : m ≤ h
  · rw [if_pos hmh, projectRows_routedUniv_total q r caps m h hmh 14,
      ← extra_routed keyCode 14 q r caps m h col]
  · simp only [extraRef, if_neg hmh]
    generalize List.filter _ binKeys = L
    induction L with
    | nil => rfl
    | cons _ L ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_add]

def computeUnivCol (cands : List (List Nat)) (col : Nat) : List (List UnivRow) :=
  let tagged := (streamFrom cands col).map (tag keyCode)
  (List.range 6).map fun m => routedUniv m 14 tagged

def computeUnivShard (c0 len : Nat) : List (List (List UnivRow)) :=
  let cands := candidates
  (List.range' c0 len).map (computeUnivCol cands)

/-- Project the `q`-independent 21-column table to a load-`q` `List (List (List Row))`. -/
def menuTableOf (caps : List Nat) (U : List (List (List UnivRow))) : List (List (List Row)) :=
  U.map fun colRows => colRows.map (projectRows caps)

#print axioms projectRows_leafUniv_total
#print axioms projectRows_routedUniv_total
#print axioms extraRef_eq_projectRows
end Uniform2752RetainedFrontUniversalMenus
