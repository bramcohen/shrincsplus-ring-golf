import Uniform2754HighEndpointCoverDP

namespace Uniform2754.EndCoverDP.Pack
open EndCovers

def arc (j x : ℕ) : Arc :=
  ⟨(2*x-1)*(1024 >>> j), min 2048 ((2*x+1)*(1024 >>> j)), j, arcWeight j x⟩

def indexAt (i j : ℕ) : ℕ :=
  (i + (1024 >>> j)) / (2 * (1024 >>> j))

theorem uniqueIndex (i j x : ℕ) (hi : i < 2048) (hj : j < 11) :
    (x < 2^j + 1 ∧ (arc j x).a ≤ i ∧ i < (arc j x).b) ↔ x = indexAt i j := by
  interval_cases j <;> norm_num [arc, indexAt, Nat.shiftRight_eq_div_pow, lt_min_iff] <;> omega

theorem single {l : List ℕ} (hn : l.Nodup) {x : ℕ}
    (h : ∀ y, y ∈ l ↔ y = x) : l = [x] := by
  match l with
  | [] => exact absurd ((h x).mpr rfl) (by simp)
  | [a] => rw [(h a).mp (by simp)]
  | a :: b :: t =>
    have e : a = b := ((h a).mp (by simp)).trans ((h b).mp (by simp)).symm
    exact absurd (show a ∈ b :: t by simp [e]) (List.nodup_cons.mp hn).1

theorem arcsAt_fast {i : ℕ} (hi : i < 2048) :
    arcsAt i = (List.range 11).map (fun j => arc j (indexAt i j)) := by
  let p := fun A : Arc => decide (A.a ≤ i ∧ i < A.b)
  change (((List.range 11).flatMap fun j => (List.range (2^j+1)).map (arc j))).filter p = _
  rw [List.filter_flatMap, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j hj
  rw [List.filter_map]
  have h : ((List.range (2^j+1)).filter (p ∘ arc j)) = [indexAt i j] := by
    apply single (List.nodup_range.filter _)
    intro x
    simp only [List.mem_filter, List.mem_range, Function.comp_apply, p, decide_eq_true_eq]
    exact uniqueIndex i j x hi (List.mem_range.mp hj)
  rw [h]
  rfl


-- Force the kernel to reduce position keys to numerals before looking up a
-- subproblem. Equal keys then share the same application in its reduction cache.
def lookupKey (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | m + 1 => f (m+1)

theorem lookupKey_eq (n : ℕ) (f : ℕ → ℕ) : lookupKey n f = f n := by
  cases n <;> rfl

-- Keep the eleven additions explicit to avoid retaining intermediate fold states.
def sumLevels (i : ℕ) (f : Arc → ℕ) : ℕ :=
  let g := fun j => f (arc j (indexAt i j))
  0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10

theorem sumLevels_eq (i : ℕ) (f : Arc → ℕ) :
    sumLevels i f = ((List.range 11).map (fun j => arc j (indexAt i j))).foldl
      (fun a A => a + f A) 0 := by rfl

-- One radix digit per fresh degree; retain the first 78 digits.
def B : ℕ := 2^352
def modulus : ℕ := B^78

abbrev Row := Option ℕ → ℕ → ℕ → ℕ

def terminal : Row := fun _ _ c => if c = 0 then 1 else 0

def step (next : Row) (prev : Option ℕ) (i c : ℕ) : ℕ :=
  (sumLevels i fun A =>
    if prev.all (fun p => decide (p < A.a)) then
      lookupKey A.b fun b =>
        B * next (some i) b c +
        match c with
        | 0 => 0
        | c' + 1 => if A.v = 0 then 0 else A.v * next (some i) b c'
    else 0) % modulus

-- A block supplies all its rows to the block on its left. Arcs may jump over
-- a whole block, in which case lookup continues in the supplied suffix.
def block : ℕ → ℕ → Row → Row
  | 0, lo, next => fun prev i c =>
      if lo < i then next prev i c else step next prev i c
  | n+1, lo, next =>
      let mid := lo + 2^n
      let right := block n mid next
      fun prev i c =>
        if mid ≤ i then right prev i c else block n lo right prev i c

def packed (c : ℕ) : ℕ := block 11 0 terminal none 0 c

end Uniform2754.EndCoverDP.Pack
