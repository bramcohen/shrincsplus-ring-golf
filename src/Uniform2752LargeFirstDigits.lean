import Uniform2752LargeFirstRank
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Rank

abbrev Digits := Fin 4 → Fin 16

structure Letter where
  digits : Digits
  mult : ℕ

def stops (r : ℕ) (target helper : Digits) (d : Fin 4) : Run where
  miss := univ.filter fun i =>
    i.val < r ∨ d.val < i.val ∨ (i.val < d.val ∧ helper i < target i)
  carry := false
  mult := 8 / 2^(d.val-r)

def stays (r : ℕ) (target helper : Digits) : Run where
  miss := univ.filter fun i => i.val < r ∨ helper i < target i
  carry := true
  mult := 2^r

def branch (r : ℕ) (t : Digits) (y : Letter) : List Run :=
  let res := stays r t y.digits ::
    ((List.finRange 4).filter fun d => r ≤ d.val).map (stops r t y.digits)
  res.map fun x => {x with mult := y.mult*x.mult}

def helpers (words : List Letter) (t : Digits) (r : ℕ) :=
  words.flatMap (branch r t)

def blocks (words : List Letter) (support : Miss) (forced : Option (Fin 4))
    (c m : ℕ) (t : Letter) : Target where
  mult := t.mult
  runs := List.replicate c (helpers words t.digits 0) ++
    List.replicate m (support.toList.flatMap fun a => helpers words t.digits (a.val+1)) ++
    forced.toList.map (fun a => helpers words t.digits (a.val+1))

def makeLaw (words : List Letter) (hn : 0 < (words.map Letter.mult).sum) (support : Miss)
    (price : Fin 8 → ℕ) : Law where
  words := (words.map Letter.mult).sum
  positive := hn
  price := price
  support := support
  count f c h m := exactTable (words.map (blocks words support f c.val m)) h.val

theorem stop_test (r : ℕ) (t y : Digits) (d : Fin 4) (D : Miss) (hd : r ≤ d.val) :
    D ⊆ (stops r t y d).miss ↔
    d ∉ D ∧ ∀ i ∈ D, r ≤ i.val → i.val < d.val → y i < t i := by
  simp only [stops,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro g
    refine ⟨fun h => ?_,fun i hi hr hi' => ?_⟩
    · have := g h
      omega
    · have := g hi
      omega
  · rintro ⟨hd',g⟩ i hi
    have ne : i ≠ d := by rintro rfl; contradiction
    have := g i hi
    omega

theorem stay_test (r : ℕ) (t y : Digits) (D : Miss) :
    D ⊆ (stays r t y).miss ↔ ∀ i ∈ D, r ≤ i.val → y i < t i := by
  simp only [stays,subset_iff,mem_filter,mem_univ,true_and]
  exact ⟨fun g i hi h => (g hi).resolve_left (by omega), fun g i hi =>
    (lt_or_ge i.val r).imp_right (g i hi)⟩

theorem branch_mass (r : ℕ) (hr : r ≤ 4) (t : Digits) (y : Letter) :
    ((branch r t y).map Run.mult).sum = y.mult * 16 := by
  have split : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have fr : List.finRange 4 = [0,1,2,3] := by decide
  rcases split with rfl|rfl|rfl|rfl|rfl <;>
    simp [branch,fr,stays,stops] <;> ring

theorem helpers_mass (words : List Letter) (r : ℕ) (hr : r ≤ 4) (t : Digits) :
    ((helpers words t r).map Run.mult).sum = 16 * (words.map Letter.mult).sum := by
  unfold helpers
  induction words with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,branch_mass _ hr,ih,
      List.map_cons,List.sum_cons,mul_add,mul_comm y.mult]

end Rank
#print axioms Rank.stop_test
#print axioms Rank.stay_test
#print axioms Rank.helpers_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
