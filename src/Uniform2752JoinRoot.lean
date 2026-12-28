import Uniform2752JoinOffers
import Uniform2752JoinPairs

/-! Relate physical root rows to the logical recovery stream before take.
The two normalized reference spaces have separate read functions. -/

namespace Uniform2752.JoinRoot
open Uniform2752.JoinReuse Uniform2752.JoinPairs
set_option autoImplicit false

variable {V P : Type} [Inhabited V]

def ptr (L : List ℕ) (i : ℕ) := L[i]?.getD 0

private theorem enumerate (L : List ℕ) :
    (List.range L.length).map (ptr L) = L := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [ptr,List.getElem?_eq_getElem hi]

variable (L R : List ℕ) (l r : ℕ → V) (agree : V → V → Bool) (pack : V → V → P)

def test (p : Pair) := agree (l p.1) (r p.2)

def physical (p : Pair) := (ptr L p.1, ptr R p.2)

theorem translate :
    rows (test l r agree) L R =
      (order (L.map l) (R.map r) agree true).map (physical L R) := by
  unfold order
  simp only [if_true,List.length_map]
  unfold rows
  conv => lhs; arg 2; rw [← enumerate L]
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have il := List.mem_range.mp hi
  conv => lhs; arg 2; arg 2; rw [← enumerate R]
  simp only [List.map_map,List.filter_map]
  apply congrArg (List.map (fun j => (ptr L i,ptr R j)))
  apply List.filter_congr
  intro j hj
  have jr := List.mem_range.mp hj
  simp [test,atPair,ptr,List.getElem?_eq_getElem il,List.getElem?_eq_getElem jr]

theorem count :
    (payloads (L.map l) (R.map r) agree pack true).length =
      (rows (test l r agree) L R).length := by
  rw [translate,payloads,List.length_map,List.length_map]

theorem lower (s cap : ℕ) (hl : L.Nodup) (hr : R.Nodup)
    (h : (JoinOffers.offers (test l r agree) s L R).length < cap) :
    (payloads (L.map l) (R.map r) agree pack true).length < cap := by
  rw [count]
  exact JoinOffers.exhaustion _ s L R hl hr h

theorem top (h : rows (test l r agree) L R = []) :
    (payloads (L.map l) (R.map r) agree pack true).length < 1 := by
  rw [count,h]
  exact Nat.zero_lt_one

#print axioms translate
#print axioms lower
#print axioms top
end Uniform2752.JoinRoot
