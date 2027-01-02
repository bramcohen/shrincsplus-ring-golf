import PairCompute
import Mathlib.Tactic.Eval
/-! A kernel-friendly form of `block` for the `PairBatch` checks.

`fastBlock` rewrites `block m n` to the same double sum in which `code` is computed from 60
packed threshold masks (`fastAbove`, shared by every word and mask) instead of three
`pack`s over `words 14` per word and mask, and `twoCodes` is written without the `fast k`
case split (`fastTwo`). The checks in `PairBatch0`..`PairBatch5` then evaluate this form with
`decide +kernel`; their statements are unchanged. -/
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

/-- `fastAbove i` lists, for `v < 20`, the packed indicator of `v > h.getD i 0` over `words 14`. -/
def fastAbove (i : ℕ) : List ℕ :=
  (List.range 20).map fun v => pack (fun h => decide (v > h.getD i 0)) (words 14)
def fastAll : ℕ := pack (fun _ => true) (words 14)
def fastNotTwelve : ℕ := pack (fun h => !decide (h.getD 1 0 = 12)) (words 14)
def fastSel (b : Bool) (x : ℕ) : ℕ := if b then x else fastAll
def fastCode (m : Mask) (t : Word) : Triple :=
  ⟨fastSel m.1 ((fastAbove 0).getD (t.getD 0 0) 0) &&& fastSel m.2.1 ((fastAbove 1).getD (t.getD 1 0) 0) &&&
     fastSel m.2.2 ((fastAbove 2).getD (t.getD 2 0) 0),
   fastSel m.1 ((fastAbove 0).getD (t.getD 0 0) 0) &&& fastSel m.2.1 0 &&&
     fastSel (m.2.2 && decide (t.getD 2 0 = 0)) fastNotTwelve,
   testWord (fun _ => choose3 m false true true)⟩

theorem fastKey (c : Bool) : decide ((if c = true then 1 else 0) = 1) = c := by cases c <;> rfl
theorem fastPackSel (f : Word → Bool) (b : Bool) :
    pack (fun h => !b || f h) (words 14) = fastSel b (pack f (words 14)) := by
  cases b <;> rfl
theorem fastPackFalse (l : List Word) : pack (fun _ => false) l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [pack, ih]
theorem fastAboveAt (i v : ℕ) (hv : v < 20) :
    (fastAbove i).getD v 0 = pack (fun h => decide (v > h.getD i 0)) (words 14) := by
  simp [fastAbove, List.getD_eq_getElem?_getD, hv]

theorem fastCodeEq (m : Mask) (t : Word) (h0 : t.getD 0 0 < 20) (h1 : t.getD 1 0 < 20)
    (h2 : t.getD 2 0 < 20) : code m t = fastCode m t := by
  obtain ⟨a, b, c⟩ := m
  have e1 : (fun h => decide (same (a, b, c) t h = 1)) = fun h =>
      ((!a || decide (t.getD 0 0 > h.getD 0 0)) && (!b || decide (t.getD 1 0 > h.getD 1 0))) &&
        (!c || decide (t.getD 2 0 > h.getD 2 0)) := by
    funext h; simp only [same, choose3]; exact fastKey _
  have e2 : (fun h => decide (near (a, b, c) t h = 1)) = fun h =>
      ((!a || decide (t.getD 0 0 > h.getD 0 0)) && (!b || false)) &&
        (!c || !decide (t.getD 2 0 = 0 ∧ h.getD 1 0 = 12)) := by
    funext h; simp only [near, choose3]; exact fastKey _
  have e4 : pack (fun h => !c || !decide (t.getD 2 0 = 0 ∧ h.getD 1 0 = 12)) (words 14) =
      fastSel (c && decide (t.getD 2 0 = 0)) fastNotTwelve := by
    cases c
    · rfl
    · by_cases z : t.getD 2 0 = 0
      · simp only [z, true_and, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, fastSel,
          ↓reduceIte, fastNotTwelve]
      · simp only [z, false_and, decide_false, Bool.not_false, Bool.or_true, Bool.and_false, fastSel,
          Bool.false_eq_true, ↓reduceIte, fastAll]
  simp only [code, fastCode, testWord]
  rw [e1, e2, ← pand, ← pand, ← pand, ← pand, e4, fastPackSel, fastPackSel, fastPackSel, fastPackSel,
    fastPackFalse, fastAboveAt 0 _ h0, fastAboveAt 1 _ h1, fastAboveAt 2 _ h2]

theorem fastBounds : ∀ p ∈ wr, p.1.getD 0 0 < 20 ∧ p.1.getD 1 0 < 20 ∧ p.1.getD 2 0 < 20 := by
  decide +kernel

theorem fastCoded (m : Mask) : coded m = wr.map fun p => (p.2, fastCode m p.1) := by
  unfold coded
  apply List.map_congr_left
  intro p hp
  obtain ⟨h0, h1, h2⟩ := fastBounds p hp
  rw [fastCodeEq m p.1 h0 h1 h2]

theorem fastBlockCode (m n : Mask) : block m n = ((wr.map fun p => (p.2, fastCode m p.1)).map fun p => p.1 *
    ((wr.map fun q => (q.2, fastCode n q.1)).map fun q => q.1 * twoCodes p.2 q.2).sum).sum := by
  rw [block, fastCoded, fastCoded]

def fastTwo (x y : Triple) : ℕ :=
  4 <<< (28 * (dot x.a y.a + dot x.b y.b + dot x.c y.c + dot x.c y.c)) +
  4 <<< (28 * (dot x.a y.b + dot x.b y.a + dot x.c y.c + dot x.c y.c)) +
  8 <<< (28 * (dot x.a y.c + dot x.b y.c + dot x.c y.a + dot x.c y.b))
theorem fastTwoEq (x y : Triple) : twoCodes x y = fastTwo x y := by
  unfold twoCodes fastTwo unitAt
  simp only [Nat.shiftLeft_eq, one_mul]
  rfl
theorem fastBlock (m n : Mask) : block m n = ((wr.map fun p => (p.2, fastCode m p.1)).map fun p => p.1 *
    ((wr.map fun q => (q.2, fastCode n q.1)).map fun q => q.1 * fastTwo p.2 q.2).sum).sum := by
  simp only [fastBlockCode, fastTwoEq]

def proposal (m n : Mask) : ℕ :=
  let l := wr.map fun p => (p.2, fastCode m p.1)
  let r := wr.map fun q => (q.2, fastCode n q.1)
  (l.map fun p => p.1 * (r.map fun q => q.1 * fastTwo p.2 q.2).sum).sum

theorem proposal_eq (m n : Mask) : block m n = proposal m n :=
  fastBlock m n

#print axioms proposal_eq
#print axioms fastKey
#print axioms fastPackSel
#print axioms fastPackFalse
#print axioms fastAboveAt
#print axioms fastCodeEq
#print axioms fastBounds
#print axioms fastCoded
#print axioms fastBlockCode
#print axioms fastTwoEq
#print axioms fastBlock
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
