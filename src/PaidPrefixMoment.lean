import PaidRetryMoment

/-!
# Prefix-weighted signing moments

The outside table `x` is shared by every visit. The salt answer is still
drawn separately as in `PaidLoop.split_moment`. Adapt the prefix argument
of `Uniform2753.Service.Tariff.Access.estimate` to these paid loops, with
arbitrary fuel, slots and state-dependent prices. A price can average over
unseen entries of the outside table. Earlier charges stay in the weight.
-/

namespace Alias29.SignRetry.PaidLoop
open ShrincsGolf Alias29.Contest Finset
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- `ready n k s x` allows a prefix reaching state `s` with `n` attempts
and `k` slots left on table `x`. A free change preserves observations
made by that prefix. -/
structure Access (S X : Type) where
  ready : Nat → Nat → S → X → Prop
  free : Nat → Nat → S → X → X → Prop

namespace Access
variable {S X A Y : Type} (a : Access S X) (p : X → PaidLoop S A)
    (V : Nat → Nat → S → ℝ)

/-- Only on the support of the weight do we require readiness and
invariance. In particular the all-zero weight needs no special case. -/
def Prefix (n k : Nat) (s : S) (W : X → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ x, W x ≠ 0 →
    a.ready n k s x ∧ ∀ y, a.free n k s x y → W y = W x

inductive Next (k : Nat) : Decision S → Nat → S → Prop
  | skip (t : S) : Next k (.skip t) (k+1) t
  | retry (t : S) : Next k (.retry t) k t

/-- A free change after this visit preserves its decision and charge,
as well as all the observations from before it. -/
def Moves : Prop :=
  ∀ n k s x, a.ready (n+1) (k+1) s x → ∀ b l t,
    Next k ((p x).visit n k s b) l t →
      a.ready n l t x ∧ ∀ y, a.free n l t x y →
        a.free (n+1) (k+1) s x y ∧
        (p y).visit n k s b = (p x).visit n k s b ∧
        (p y).charge n k s b = (p x).charge n k s b

/-- Setup can depend on previously read entries. Include both the
initial state and the cost, including any terminal reserve. -/
def Start (fuel slots : Nat) : Prop :=
  ∀ x, a.ready fuel slots (p x).start x ∧
    ∀ y, a.free fuel slots (p x).start x y →
      (p y).start = (p x).start ∧ (p y).setup = (p x).setup

def cell [DecidableEq Y] (t : X → Y) (W : X → ℝ) (v : Y) (x : X) :=
  if t x = v then W x else 0

private theorem parts [Fintype X] [DecidableEq Y] (t : X → Y) (W : X → ℝ) (G : Y → X → ℝ) :
    (𝔼 x, W x * G (t x) x) = ∑ v ∈ univ.image t, 𝔼 x, cell t W v x * G v x := by
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (t x) (mem_image_of_mem t (mem_univ x))]
  · simp [cell]
  · intro v _ ne
    simp only [cell, if_neg (Ne.symm ne), zero_mul]

/-- Restrict the outside table to one observed decision. The conditional
weight includes the visit's exponential cost, which may vary inside the
cell. No division by the probability of this decision is needed. -/
theorem descend (moves : a.Moves p) {n k : Nat} {s : S} {W : X → ℝ}
    (ok : a.Prefix (n+1) (k+1) s W) (b : A)
    {f : Decision S} {l : Nat} {t : S} (go : Next k f l t) :
    a.Prefix n l t (cell (fun x => (p x).visit n k s b)
      (fun x => W x * blockRate BUDGET_SIGN ^ (p x).charge n k s b) f) := by
  constructor
  · intro x
    unfold cell
    split
    · exact mul_nonneg (ok.1 _) (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)
    · exact le_rfl
  intro x nz
  by_cases hit : (p x).visit n k s b = f
  · rw [cell, if_pos hit] at nz
    obtain ⟨r, same⟩ := ok.2 x (left_ne_zero_of_mul nz)
    obtain ⟨next, free⟩ := moves n k s x r b l t (hit.symm ▸ go)
    refine ⟨next, fun y hy => ?_⟩
    obtain ⟨prev, visit, charge⟩ := free y hy
    rw [cell, cell, visit, charge, same y prev]
  · exact (nz (if_neg hit)).elim

variable [Fintype X] [Fintype A]

/-- The step bound averages the one-draw price over the outside table
with each admissible prefix weight. The continuation value has no table
parameter. It may depend on all observations carried in the state. -/
def Paid : Prop :=
  ∀ n k s W, a.Prefix (n+1) (k+1) s W →
    (𝔼 x, W x * (p x).stepPrice V n k s) ≤ (𝔼 x, W x) * V (n+1) (k+1) s

structure Bound : Prop where
  empty : ∀ k s x, a.ready 0 k s x → 1 ≤ V 0 k s
  stop : ∀ n s x, a.ready n 0 s x → 1 ≤ V n 0 s
  moves : a.Moves p
  paid : a.Paid p V

variable [Nonempty A]

private theorem terminal {n k : Nat} {s : S} {W : X → ℝ}
    (ok : a.Prefix n k s W) (term : ∀ x, a.ready n k s x → 1 ≤ V n k s) :
    (𝔼 x, W x * 1) ≤ (𝔼 x, W x) * V n k s := by
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases zero : W x = 0
  · simp [zero]
  exact mul_le_mul_of_nonneg_left (term x (ok.2 x zero).1) (ok.1 x)

/-- Bound the exponential moment on the original table. Each induction
step exposes one fresh salt answer and keeps the same table throughout
the remaining run. -/
theorem estimate (valid : a.Bound p V) (n k : Nat) (s : S) (W : X → ℝ)
    (ok : a.Prefix n k s W) :
    (𝔼 x, W x * (p x).moment n k s) ≤ (𝔼 x, W x) * V n k s := by
  induction n generalizing k s W with
  | zero => simpa [moment, blocks] using a.terminal V ok (valid.empty k s)
  | succ n ih =>
    cases k with
    | zero => simpa [moment, blocks] using a.terminal V ok (valid.stop (n+1) s)
    | succ k =>
      refine le_trans ?_ (valid.paid n k s W ok)
      simp only [split_moment, stepPrice, mul_expect, ← mul_assoc]
      rw [expect_comm, expect_comm (f := fun (x : X) (b : A) =>
        W x * blockRate BUDGET_SIGN ^ (p x).charge n k s b *
          continuation V n k ((p x).visit n k s b))]
      apply expect_le_expect
      intro b _
      let t (x : X) := (p x).visit n k s b
      let weight (x : X) := W x * blockRate BUDGET_SIGN ^ (p x).charge n k s b
      rw [parts t weight (fun f x => continuation (p x).moment n k f),
        parts t weight (fun f _ => continuation V n k f)]
      refine sum_le_sum fun f _ => ?_
      have use (l u) (go : Next k f l u) :
          (𝔼 x, cell t weight f x * (p x).moment n l u) ≤
          𝔼 x, cell t weight f x * V n l u := by
        rw [← expect_mul]
        exact ih l u _ (a.descend p valid.moves ok b go)
      cases f with
      | issue => exact le_rfl
      | skip u => exact use _ u (.skip u)
      | retry u => exact use _ u (.retry u)

/-- Average setup and the starting price together. A costly setup and
an expensive continuation can be correlated through the same table. -/
theorem initial (valid : a.Bound p V) {fuel slots : Nat} (init : a.Start p fuel slots) :
    (𝔼 x, blockRate BUDGET_SIGN ^ (p x).setup * (p x).moment fuel slots (p x).start) ≤
      𝔼 x, blockRate BUDGET_SIGN ^ (p x).setup * V fuel slots (p x).start := by
  let _ : DecidableEq S := Classical.typeDecidableEq _
  let start (x : X) := (p x).start
  let weight (x : X) := blockRate BUDGET_SIGN ^ (p x).setup
  rw [parts start weight (fun s x => (p x).moment fuel slots s),
      parts start weight (fun s _ => V fuel slots s)]
  refine sum_le_sum fun s _ => ?_
  rw [← expect_mul]
  apply a.estimate p V valid
  constructor
  · intro x
    unfold cell weight
    split
    · exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
    · exact le_rfl
  intro x nz
  by_cases hit : start x = s
  · subst s
    obtain ⟨ready, free⟩ := init x
    refine ⟨ready, fun y hy => ?_⟩
    obtain ⟨same, cost⟩ := free y hy
    simp only [cell, start, weight, same, cost]
  · exact (nz (if_neg hit)).elim

#print axioms descend
#print axioms estimate
#print axioms initial
end Access
end
end Alias29.SignRetry.PaidLoop
