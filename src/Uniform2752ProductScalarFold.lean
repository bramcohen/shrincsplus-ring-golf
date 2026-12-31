import Uniform2752ProductFold
import Uniform2752FinalPProductScalarV2

namespace Uniform2752ProductScalarFold
open Uniform2754 Uniform2754.ChainDetailed.Product Uniform2754.Small.Packed
open Short2755.Primary.RootGame.Alias29
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def numerator (L : Uniform2754.Small.Packed.Low)
    (u b q : ℕ) (nextT : ℕ → ℕ) (k' : ℕ) : ℕ :=
  let N := q - k'
  let p := Uniform2754.Small.Packed.num u b
  let d_rate := Uniform2754.Small.Packed.den u b
  let yMat : List (List ℕ) :=
    List.ofFn (n := N + 1) fun m =>
      List.ofFn (n := q + 1) fun idx =>
        yInt L u b q k' m.val idx.val
  let cMat : List (List ℕ) :=
    List.ofFn (n := N + 1) fun w =>
      List.ofFn (n := N + 1) fun m =>
        selWeightInt p d_rate N w.val m.val
  let pMax (idx : ℕ) : ℕ :=
    maxOverW (fun w =>
      let cw := cMat.getD w []
      Uniform2754.Small.Packed.totalN
        (fun m => cw.getD m 0 * (yMat.getD m []).getD idx 0) (N + 1)) N
  totalN (fun idx => pMax idx * nextT idx) (q + 1)

def divisor (u b q k : Nat) :=
  den u b ^ (q-k) * 111 ^ (q-k) * yCommonDen u b q k

abbrev Line := Nat → Nat
def keep (q : Nat) (f : Line) : Line :=
  let bank := ((List.range (q+1)).map f).toArray
  fun k => if k < q+1 then bank[k]?.getD 0 else f k

theorem keep_eq (q : Nat) (f : Line) : keep q f = f := by
  funext k
  unfold keep
  by_cases h : k < q+1
  · simp [h, List.getElem?_toArray, List.getElem?_map, List.getElem?_range h]
  · simp [h]

variable (L : Uniform2754.Small.Packed.Low) (q u : Nat)

def advance (b : Nat) (v : Line) : Line :=
  keep q fun k => ceilDiv (numerator L u b q v k) (divisor u b q k)

theorem advance_ok (hu : Reentry.Width u) (b : Nat) (hb : b < 11) (v : Line) :
    checkBlockStep L q u b (advance L q u b v) v = true := by
  unfold checkBlockStep
  refine List.all_eq_true.mpr fun k _ => ?_
  have hden := (denom_rate hu b hb).1
  have hy := yCommonDen_pos u b q k
  have hd : 0 < divisor u b q k := by
    unfold divisor
    positivity
  unfold advance
  rw [keep_eq]
  exact natLeBool_iff.mpr (ceil_bound (numerator L u b q v k) _ hd)

def stack : Nat → Nat → Line
  | 0 => fun _ => keep q fun k => ChainGuard.seed k (q-k)
  | d+1 =>
    let earlier := stack d
    let b := 10-d
    let v := advance L q u b (earlier (b+1))
    fun j => if j = b then v else earlier j

theorem stack_ok (hu : Reentry.Width u) (d : Nat) (hd : d ≤ 11) :
    stack L q u d 11 = (fun k => ChainGuard.seed k (q-k)) ∧
    ∀ b, b < 11 → 11 ≤ b+d →
      checkBlockStep L q u b (stack L q u d b) (stack L q u d (b+1)) = true := by
  induction d with
  | zero =>
    constructor
    · rw [stack, keep_eq]
    · intro b hb h
      omega
  | succ d ih =>
    obtain ⟨seed, rest⟩ := ih (by omega)
    have old : ∀ j, 10-d < j → stack L q u (d+1) j = stack L q u d j := by
      intro j hj
      simp only [stack, if_neg (show j ≠ 10-d by omega)]
    constructor
    · exact (old 11 (by omega)).trans seed
    intro b hb h
    rw [old (b+1) (by omega)]
    by_cases eq : b = 10-d
    · subst b
      have atNew : stack L q u (d+1) (10-d) =
          advance L q u (10-d) (stack L q u d (10-d+1)) := by
        simp only [stack, if_pos rfl]
      rw [atNew]
      exact advance_ok L q u hu _ hb _
    · rw [old b (by omega)]
      exact rest b hb (by omega)

def radii (V : Nat → Line) (u b k m : Nat) :=
  rounded (L (shape u b) k m) (V (b+1)) (k+m) (fullDenom u b k m)

theorem generated_ok (hu : Reentry.Width u) :
    let V := stack L q u 11
    checkCellScalar L q u V (V 0) (radii L V u) = true := by
  let V := stack L q u 11
  obtain ⟨seed, blocks⟩ := stack_ok L q u hu 11 le_rfl
  change checkCellScalar L q u V (V 0) (radii L V u) = true
  unfold checkCellScalar
  simp only [Bool.and_eq_true_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun k _ => natLeBool_iff.mpr ?_
    change ChainGuard.seed k (q-k) ≤ stack L q u 11 11 k
    rw [seed]
  · exact List.all_eq_true.mpr fun b hb => blocks b (List.mem_range.mp hb) (by omega)
  · refine List.all_eq_true.mpr fun k _ => ?_
    split
    · exact natLeBool_iff.mpr le_rfl
    · rfl
  · unfold checkCellRadii
    exact List.all_eq_true.mpr fun _ _ => List.all_eq_true.mpr fun _ _ =>
      List.all_eq_true.mpr fun _ _ => natLeBool_iff.mpr le_rfl

#print axioms keep_eq
#print axioms advance_ok
#print axioms stack_ok
#print axioms generated_ok

end Uniform2752ProductScalarFold
