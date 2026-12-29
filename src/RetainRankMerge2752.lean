import RetainRankOutput2752
import RetainCommon2752

namespace RetainPacked2752.RankDot
open RetainBatch2752
set_option autoImplicit false
set_option exponentiation.threshold 2048

def vector (u b q : ℕ) (a : Row) (V : Vec) : Batch Output :=
  if a.k+a.x+a.n ≤ q then
    if fitsVec V (2^590) (a.n+1) then
      cachedRow u b q a.n a.window a.inc a.seen V
    else if fitsVec V (2^1180-1) (a.n+1) then
      cachedSplit u b q a.n a.window a.inc a.seen V
    else
      allTags q (a.k+a.n) a.n a.window V
        ((den u b)^(q-a.n) * (16*Alias29.FastRows.radix b)^(q-(a.k+a.n)))
        (fun e => cachedBill u b a.k a.n a.inc a.seen (basis e))
  else []

theorem vector_eq (F : Price) (u b q : ℕ) (a : Row) (V : Vec) :
    value (priceAt F) (vector u b q a V) = value (priceAt F) (cachedVec u b q a V) := by
  rw [vector, cachedVec]
  split
  · split
    · rfl
    split
    · rfl
    rw [allTags_eq]
    rfl
  · rfl

theorem render_eq (F : Price) (u b q : ℕ) (xs : Bundles Row) :
    value (priceAt F) (render (vector u b q) xs) =
      value (priceAt F) (render (cachedVec u b q) xs) := by
  unfold render
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, List.flatMap_cons, append_eq, append_eq, vector_eq, ih]

def merge (u b q : ℕ) (xs : Batch Output) (ys : Batch Entry) :=
  bundle rowIndex 26 (vector u b q)
    (expand (regularGood u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

theorem merge_eq (F : Price) (u b q : ℕ) (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (merge u b q xs ys) = value (priceAt F) (cachedMerged u b q xs ys) := by
  rw [merge, cachedMerged, cachedRows, append_eq, append_eq, bundle, bundle, render_eq]

def massAt (s : Config) : ℕ → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
      radix stateIndex 27 (merge s.u b s.q (massAt s b)
        (scale (Products.multiplier s.u s.q b) (youngList s.u b s.q (mass s (b-1)))))

end RetainPacked2752.RankDot
