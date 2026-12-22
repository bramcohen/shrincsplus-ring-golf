import Uniform2754LightLiveTile

/-! UNTESTED. Init-only numeric band checks for the tail and root stages, from the fixed `(k, x)` count
and lane views of `LightLiveTile`. `liveCheck` is the gate of one window (scale, `livePass` against the
capped row value), `liveSlice` loops over the `y` and `z` ranges that the tag allows, `liveBand` visits the
`width` consecutive fields of the two groups selected by `k` (skipping labels that `x` cannot carry),
and `liveTailBand` and `liveRootBand` fix the tail layouts (16 slot fields and 8 extra fields, 4 root fields).
`liveSlice_iff` states the slice check as one bounded universal statement. No `sorry`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill

def tagFloor (t : Nat) : Nat := if t = 0 then 0 else 1

def liveCheck (D R q scale k x y z a c d : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (cap : Nat) (h : Bool) : Bool :=
  let v := liveScale q scale k x y z p h
  decide (v = 0 ∨ 999 * livePass D R q k x y a c prev (T y z c d) (K h) ≤ cap * v)

def liveSlice (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (h : Bool) (t cap : Nat) : Bool :=
  (List.range (q-k-x+1)).all fun y =>
    decide (y < tagFloor (t/4%4)) ||
    (List.range (q-k-x-y+1)).all fun z =>
      decide (z < tagFloor (t%4)) ||
      liveCheck D R q scale k x y z (t/16) (t/4%4) (t%4) p prev T K cap h

def liveBand (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (width : Nat) (key row : Nat → Nat) : Bool :=
  let side := fun (h : Bool) =>
    (List.range width).all fun j =>
      let n := width*(3*h.toNat + min k 2)+j
      if x < tagFloor (key n/16) then true
      else liveSlice D R q scale k x p prev T K h (key n) (row n)
  side false && side true

def liveTailBand (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (slots extra : Nat → Nat) : Bool :=
  liveBand D R q scale k x p prev T K 16 (fun n => 4*(n%16)) slots &&
    liveBand D R q scale k x p prev T K 8 (fun n => 16*(n/2%4)+4*(n%2)+1) extra

def liveRootBand (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (hits : Nat → Nat) : Bool :=
  liveBand D R q scale k x p prev T K 4 (fun n => 16*(n%4)) hits

theorem liveSlice_iff (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (h : Bool) (t cap : Nat) :
    liveSlice D R q scale k x p prev T K h t cap = true ↔
      ∀ y, tagFloor (t/4%4) ≤ y → y ≤ q-k-x → ∀ z, tagFloor (t%4) ≤ z → z ≤ q-k-x-y →
        liveCheck D R q scale k x y z (t/16) (t/4%4) (t%4) p prev T K cap h = true := by
  simp only [liveSlice, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro all y hy1 hy2 z hz1 hz2
    rcases all y (by omega) with c | c
    · omega
    · rcases c z (by omega) with c' | c'
      · omega
      · exact c'
  · intro all y hy
    by_cases c : y < tagFloor (t/4%4)
    · exact Or.inl c
    · right
      intro z hz
      by_cases c' : z < tagFloor (t%4)
      · exact Or.inl c'
      · exact Or.inr (all y (by omega) (by omega) z (by omega) (by omega))

#print axioms liveSlice_iff
end Uniform2754.LightPriceDigits
