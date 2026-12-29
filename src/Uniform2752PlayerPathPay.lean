import Uniform2752PlayerPathCount
import Uniform2752PlayerPathPolicy

/-! The player path, §4 of `docs/reduction/Uniform2754WorkerThreePlayerPath.md`: the payment
(4) at one usable k.

The probability space is `Ω × Fin N × Fin N` with the uniform law: `ω` holds every source but
the two key halves `α, σ`.  It carries the tape, the nonreader and reader data, and the
backgrounds.

* `candidates`: the key candidate of each first read on a serviced history.  For a salt read
  it is α in words 1, 2.  For a coefficient read it is σ in words 2, 3.  For a bottom read it
  is the x operand.  `la_add_lh`: their number is exactly `Seed.J`, the count of first reads
  that `Seed.fee_sum` charges floorQ each.
* `pay`: the named inputs are part of the statement:
  - (ii) §4.1: the serviced snapshots `snaps ω` depend on `ω` only, not on the halves.  This
    is the type of `snaps`.
  - (i) §4.2: `incl`, pointwise `W ≤ 1_R + U + 1_B + 1_I`, where `I` is a coordinate match
    against the candidates on the list.
  Then `Σ W ≤ Σ 1_R + Σ U + Σ 1_B + N · Σ_ω J`.
* `pay_mean`: the same averaged, with `f = 1/N`:
  `E[W] ≤ Pr[R] + E[U] + Pr[B] + f·E[J]`.
  With (iii) `E[U] ≤ E[Σ gᵒ]` and `Seed.fee_sum` this is (4): the seed part of the posted fee
  is exactly `floorQ · J`.
  R, U and B are arbitrary functions of the whole sample.  Their bounds are the other
  comparison cases, which this note does not claim. -/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)
open scoped Classical
open Finset
noncomputable section

variable {sz : Sizes} {K : Type} {n : ℕ}

/-- The salt candidate α: words one and two. -/
def candA (q : Query) : ℕ := (q.2.toNat / 2^64) % 2^128

/-- The σ candidate: words two and three of a coefficient read, else the bottom x operand. -/
def candS (q : Query) : ℕ := if Coef q then (q.2.toNat / 2^128) % 2^128 else q.2.toNat / 2^383

def isSalt : Snapshot sz K → Prop
  | some ((.ask q _, _), _) => Salt q
  | _ => False

def candOf (side : Bool) : Snapshot sz K → ℕ
  | some ((.ask q _, _), _) => if side then candA q else candS q
  | _ => 0

/-- The first reads of the salt form, and of the two σ forms. -/
def stepsA (snaps : Fin n → Snapshot sz K) : Finset (Fin n) :=
  univ.filter (fun i => First (snaps i) ∧ isSalt (snaps i))
def stepsS (snaps : Fin n → Snapshot sz K) : Finset (Fin n) :=
  univ.filter (fun i => First (snaps i) ∧ ¬ isSalt (snaps i))

def la (snaps : Fin n → Snapshot sz K) : List ℕ := (stepsA snaps).toList.map (fun i => candOf true (snaps i))
def lh (snaps : Fin n → Snapshot sz K) : List ℕ := (stepsS snaps).toList.map (fun i => candOf false (snaps i))

theorem la_add_lh (snaps : Fin n → Snapshot sz K) : (la snaps).length + (lh snaps).length = J snaps := by
  unfold la lh stepsA stepsS J
  rw [List.length_map, List.length_map, Finset.length_toList, Finset.length_toList,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases f : First (snaps i) <;> by_cases t : isSalt (snaps i) <;> simp [f, t]

def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_sum {N : ℕ} (l1 l2 : List ℕ) :
    (∑ a : Fin N, ∑ s : Fin N, ind (a.val ∈ l1 ∨ s.val ∈ l2)) = ((hitPairs N l1 l2).card : ℚ) := by
  unfold hitPairs ind
  rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split <;> simp

/-- (4) at one usable k, unnormalized. -/
theorem pay {Ω : Type} [Fintype Ω] (N : ℕ) (snaps : Ω → Fin n → Snapshot sz K)
    (W U : Ω → Fin N → Fin N → ℚ) (R B : Ω → Fin N → Fin N → Prop)
    (incl : ∀ ω a s, W ω a s ≤ ind (R ω a s) + U ω a s + ind (B ω a s) +
      ind (a.val ∈ la (snaps ω) ∨ s.val ∈ lh (snaps ω))) :
    (∑ ω, ∑ a, ∑ s, W ω a s) ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) + N * ∑ ω, (J (snaps ω) : ℚ) := by
  have step : ∀ ω, (∑ a : Fin N, ∑ s : Fin N, ind (a.val ∈ la (snaps ω) ∨ s.val ∈ lh (snaps ω))) ≤
      N * (J (snaps ω) : ℚ) := fun ω => by
    rw [ind_sum]
    have c := pair_count N (la (snaps ω)) (lh (snaps ω))
    rw [la_add_lh] at c
    have : ((hitPairs N (la (snaps ω)) (lh (snaps ω))).card : ℚ) ≤ (J (snaps ω) * N : ℕ) := by
      exact_mod_cast c
    push_cast at this
    linarith
  calc (∑ ω, ∑ a, ∑ s, W ω a s)
      ≤ ∑ ω, ∑ a, ∑ s, (ind (R ω a s) + U ω a s + ind (B ω a s) +
          ind (a.val ∈ la (snaps ω) ∨ s.val ∈ lh (snaps ω))) :=
        sum_le_sum fun ω _ => sum_le_sum fun a _ => sum_le_sum fun s _ => incl ω a s
    _ = (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
          (∑ ω, ∑ a, ∑ s, ind (B ω a s)) +
          ∑ ω, ∑ a : Fin N, ∑ s : Fin N, ind (a.val ∈ la (snaps ω) ∨ s.val ∈ lh (snaps ω)) := by
        simp only [sum_add_distrib]
    _ ≤ _ := by
        have := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => step ω
        rw [← mul_sum] at this
        linarith

/-- (4) averaged over `Ω × Fin N × Fin N`, with `f = 1/N`. -/
theorem pay_mean {Ω : Type} [Fintype Ω] (N : ℕ) (hN : 0 < N) (snaps : Ω → Fin n → Snapshot sz K)
    (W U : Ω → Fin N → Fin N → ℚ) (R B : Ω → Fin N → Fin N → Prop)
    (incl : ∀ ω a s, W ω a s ≤ ind (R ω a s) + U ω a s + ind (B ω a s) +
      ind (a.val ∈ la (snaps ω) ∨ s.val ∈ lh (snaps ω))) :
    let M : ℚ := Fintype.card Ω * (N * N)
    (∑ ω, ∑ a, ∑ s, W ω a s) / M ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) / M + (∑ ω, ∑ a, ∑ s, U ω a s) / M +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) / M +
        (1 / N) * ((∑ ω, (J (snaps ω) : ℚ)) / Fintype.card Ω) := by
  intro M
  have p := pay N snaps W U R B incl
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have : M = 0 := by simp [M, h0]
    simp [this, h0]
  have hq : (0 : ℚ) < N := by exact_mod_cast hN
  have hΩ : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast hpos
  have hM : 0 < M := by positivity
  have last : (N * ∑ ω, (J (snaps ω) : ℚ)) / M =
      (1 / N) * ((∑ ω, (J (snaps ω) : ℚ)) / Fintype.card Ω) := by
    simp only [M]
    field_simp
  rw [← last, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right p hM.le

#print axioms la_add_lh
#print axioms pay
#print axioms pay_mean
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
