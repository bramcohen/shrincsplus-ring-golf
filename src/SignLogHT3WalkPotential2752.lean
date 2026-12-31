import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
The potential of the HT3 first pass (docs/reduction/HT3FirstPassWalk2752.md).

Frames are heap indices: the root is 1, joins are `2 ≤ j < 412` and tips are `412 ≤ j < 824`.
`cap j` is the record capacity of `generators/ht3_image_2752.py` `ROWS[3]`.

The charges are exact triangular sums. Record `n` of a frame pays `recCost n = 7n + 435`:
its twin scan over `n` older entries, the insertion and one descent chain. STEP `x` of a join
pays `stepCost x = 4(x/2 + 1) + 40`: a scan of at most `x/2 + 1` partners, the advance and the
reseek.

* `recLeft N c = Σ_{c ≤ n < N} recCost n` and `stepLeft M x = Σ_{x ≤ y < M} stepCost y`, in
  closed form.
* `phi c st` : the records each nonroot frame can still take plus the STEPs each join can still
  take.
* `phi_record`, `phi_step` : one more record (STEP) lowers `phi` by exactly its cost.
* `phi_le` : `phi c st ≤ phi0 = 685593058`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk

/-- `ROWS[3]` of the generator: frames below `upper` have capacity `t`. -/
def cap (j : Nat) : Nat :=
  if j < 2 then 1 else if j < 4 then 7183 else if j < 8 then 1492 else if j < 16 then 543
  else if j < 32 then 263 else if j < 64 then 180 else if j < 128 then 144
  else if j < 206 then 140 else if j < 256 then 14 else if j < 412 then 13 else 5

/-- The STEP bound of a join: two draws per child record, plus the exhausting draw. -/
def stepCap (j : Nat) : Nat := 2 * cap (2 * j) + 1

def recCost (n : Nat) : Nat := 7 * n + 435
def stepCost (x : Nat) : Nat := 4 * (x / 2 + 1) + 40

/-- `Σ_{n < N} recCost n`. -/
def recSum (N : Nat) : Nat := 7 * (N * (N - 1) / 2) + 435 * N

/-- `Σ_{x < M} stepCost x`. -/
def stepSum (M : Nat) : Nat := 4 * ((M / 2) * (M / 2 - 1) + (M % 2) * (M / 2)) + 44 * M

theorem half_succ (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ m =>
    have e : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [e, Nat.add_mul_div_left _ _ (by decide)]
    simp

theorem recSum_succ (n : Nat) : recSum (n + 1) = recSum n + recCost n := by
  unfold recSum recCost
  rw [Nat.add_sub_cancel, half_succ]
  ring

theorem stepSum_succ (x : Nat) : stepSum (x + 1) = stepSum x + stepCost x := by
  unfold stepSum stepCost
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have a : (2 * k + 1) / 2 = k := by omega
    have b : (2 * k + 1) % 2 = 1 := by omega
    have c : 2 * k / 2 = k := by omega
    have d : 2 * k % 2 = 0 := by omega
    rw [a, b, c, d]
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  · have a : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have b : (2 * k + 1 + 1) % 2 = 0 := by omega
    have c : (2 * k + 1) / 2 = k := by omega
    have d : (2 * k + 1) % 2 = 1 := by omega
    rw [a, b, c, d]
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring

theorem recSum_mono {a b : Nat} (h : a ≤ b) : recSum a ≤ recSum b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [recSum_succ]; omega

theorem stepSum_mono {a b : Nat} (h : a ≤ b) : stepSum a ≤ stepSum b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [stepSum_succ]; omega

def recLeft (N c : Nat) : Nat := recSum N - recSum c
def stepLeft (M x : Nat) : Nat := stepSum M - stepSum x

def nodes : Finset Nat := Finset.Ico 2 824
def joins : Finset Nat := Finset.Ico 1 412

def phi (c st : Nat → Nat) : Nat :=
  (∑ j ∈ nodes, recLeft (cap j) (c j)) + ∑ j ∈ joins, stepLeft (stepCap j) (st j)

theorem sum_update (s : Finset Nat) (f : Nat → Nat → Nat) (c : Nat → Nat) {j : Nat} (hj : j ∈ s)
    (v : Nat) :
    (∑ i ∈ s, f i (Function.update c j v i)) + f j (c j) = (∑ i ∈ s, f i (c i)) + f j v := by
  rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => f i (c i)) hj]
  have rest : ∑ i ∈ s.erase j, f i (Function.update c j v i) = ∑ i ∈ s.erase j, f i (c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, rest]
  omega

theorem phi_record (c st : Nat → Nat) {j : Nat} (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j) :
    phi (Function.update c j (c j + 1)) st + recCost (c j) = phi c st := by
  have mem : j ∈ nodes := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update nodes (fun i x => recLeft (cap i) x) c mem (c j + 1)
  have mono := recSum_mono (Nat.succ_le_of_lt room)
  have split : recLeft (cap j) (c j) = recLeft (cap j) (c j + 1) + recCost (c j) := by
    unfold recLeft
    rw [recSum_succ] at mono ⊢
    omega
  unfold phi
  omega

theorem phi_step (c st : Nat → Nat) {j : Nat} (lo : 1 ≤ j) (hi : j < 412)
    (room : st j < stepCap j) :
    phi c (Function.update st j (st j + 1)) + stepCost (st j) = phi c st := by
  have mem : j ∈ joins := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update joins (fun i x => stepLeft (stepCap i) x) st mem (st j + 1)
  have mono := stepSum_mono (Nat.succ_le_of_lt room)
  have split : stepLeft (stepCap j) (st j) = stepLeft (stepCap j) (st j + 1) + stepCost (st j) := by
    unfold stepLeft
    rw [stepSum_succ] at mono ⊢
    omega
  unfold phi
  omega

def phi0 : Nat := (∑ j ∈ nodes, recSum (cap j)) + ∑ j ∈ joins, stepSum (stepCap j)

theorem phi_le (c st : Nat → Nat) : phi c st ≤ phi0 := by
  unfold phi phi0
  exact Nat.add_le_add
    (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)
    (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)

theorem phi0_eq : phi0 = 685593058 := by decide +kernel

#print axioms half_succ
#print axioms recSum_succ
#print axioms stepSum_succ
#print axioms sum_update
#print axioms phi_record
#print axioms phi_step
#print axioms phi_le
#print axioms phi0_eq

end Alias29.U2752.SignerLog.HT3Walk
