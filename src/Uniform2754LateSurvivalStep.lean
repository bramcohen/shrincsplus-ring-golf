import Uniform2754LateAliveRecord
/-!
Survival fold over alive buckets (danieljperry-c1, survival route; statements approved by primary
at 20261218T134647Z).

`census k hn hc p'` is the killed part at the first-failure date `j + c`.  It is reached through
the alive population: the survival vector

  `S j p = unitCap k * avg_x probability (b alive at j, labelled p at j)`

moves four dates per block by a kernel `K`, and the census at `j + c` (`1 ≤ c ≤ 4`) is read off
`S j` by a kill kernel `Kf`.  Labels are `lab j x hj b = (aliveRec k x hn hj b).profile`
(`Uniform2754LateAliveRecord.lean`), which on first-failure buckets is the census region label.

**Named inputs.**  `K` and `Kf` are parameters, to be discharged later from the per-bucket
`ReleaseMarkov` hypothesis plus the release law.  Both are **uniform in the ticket `x`**.

* `SurvivalKernel hj hj4 K` is exactly: for every ticket `x` and profiles `p p'`,
  `probability (b ↦ Alive j b ∧ lab j b = p ∧ Alive (j+4) b ∧ lab (j+4) b = p')`
  `≤ K p p' * probability (b ↦ Alive j b ∧ lab j b = p)`.
* `KillKernel hj hc Kf` is exactly: for every ticket `x` and profile `p'`,
  `∑ H ∈ regions (date j + c) x with regionLabel = p', regionWeight H`
  `≤ ∑ p ∈ grid n, Kf p p' * probability (b ↦ Alive j b ∧ lab j b = p)`
  (regions and their weights on the left, alive buckets on the right).

Results.
* `alive_mono`, `bit_le`, `profileOf_inGrid`, `lab_inGrid`, `indSplit`, `probSplit`.
* `S0_eq`: at date 0 every bucket is alive, so `S 0` is the label law of date 0.
* `survivalStep : S (j+4) p' ≤ ∑ p ∈ grid n, K p p' * S j p`.
* `killStep : census k hn hc p' ≤ ∑ p ∈ grid n, Kf p p' * S j p`.
* `fold` (final theorem): with block kernels `K i` at dates `4 i` and a kill kernel at `4 m`,
  `census (4 m + c) p' ≤ ∑ p ∈ grid n, Kf p p' * vec K m p`, where `vec K 0 = S 0` and
  `vec K (i+1) p' = ∑ p ∈ grid n, K i p p' * vec K i p`: one matrix product `Kf K_{m-1} … K_0 S_0`,
  computed by the pricing side, not bounded in closed form.

New file only; nothing upstream changes.  Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-! ### Helpers -/

theorem alive_mono {c : ℕ} {b : Bucket n} (h : Alive k (j + c) x b) : Alive k j x b :=
  ⟨by have := h.1; omega, fun t ht => h.2 t (by omega)⟩

theorem bit_le (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (s t : ℕ) :
    bit R r d s t ≤ 1 := by
  unfold bit; split <;> omega

theorem profileOf_inGrid (C R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (j : ℕ) :
    profileOf n C R r d j ∈ grid n := by
  have b1 := bit_le R r d (j - j % 4 - 4) (j - j % 4)
  have b2 := bit_le R r d (j - j % 4 - 8) (j - j % 4 - 4)
  have b3 := bit_le R r d (j - j % 4 - 12) (j - j % 4 - 8)
  unfold grid
  refine mem_image.mpr ⟨((profileOf n C R r d j).recent, (profileOf n C R r d j).high,
    (profileOf n C R r d j).mid), ?_, rfl⟩
  simp only [mem_product, mem_range, profileOf, packed]
  split_ifs <;> omega

theorem avgSum {A I : Type} [Fintype A] (s : Finset I) (F : A → I → ℚ) :
    avg (fun a => ∑ i ∈ s, F a i) = ∑ i ∈ s, avg (fun a => F a i) := by
  unfold avg
  rw [←sum_div, sum_comm]

/-- Split an indicator by a label that always lies in the grid when the event holds. -/
theorem indSplit (P : Prop) (l : Profile) (hl : P → l ∈ grid n) :
    Masks.ind P = ∑ p ∈ grid n, Masks.ind (P ∧ l = p) := by
  by_cases hP : P
  · have e : ∀ p, Masks.ind (P ∧ l = p) = if l = p then (1 : ℚ) else 0 := by
      intro p; unfold Masks.ind; simp only [hP, true_and]
    simp only [e]
    rw [sum_ite_eq, if_pos (hl hP)]
    unfold Masks.ind; simp only [hP, if_true]
  · have e : ∀ p, Masks.ind (P ∧ l = p) = (0 : ℚ) := by
      intro p; unfold Masks.ind; simp only [hP, false_and, if_false]
    simp only [e, sum_const_zero]
    unfold Masks.ind; simp only [hP, if_false]

theorem probSplit {A : Type} [Fintype A] (P : A → Prop) (l : A → Profile)
    (hl : ∀ a, P a → l a ∈ grid n) :
    probability P = ∑ p ∈ grid n, probability (fun a => P a ∧ l a = p) := by
  unfold probability
  rw [←avgSum]
  congr 1
  funext a
  exact indSplit (P a) (l a) (hl a)

/-! ### The survival vector and the two kernels -/

variable (k : Fin 3) (hn : 0 < n)

/-- The label of a bucket at date `j`. -/
def lab (j : ℕ) (x : Ticket) (hj : j < 44) (b : Bucket n) : Profile :=
  (aliveRec k x hn hj b).profile

theorem lab_inGrid (hj : j < 44) (b : Bucket n) : lab k hn j x hj b ∈ grid n :=
  profileOf_inGrid _ _ _ _ _

/-- Survival vector: mass of buckets alive at `j` with label `p`. -/
def S (hj : j < 44) (p : Profile) : ℚ :=
  Load.unitCap k * avg (fun x : Ticket =>
    probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p))

/-- One block of survival, per bucket and uniform in the ticket. -/
def SurvivalKernel (hj : j < 44) (hj4 : j + 4 < 44) (K : Profile → Profile → ℚ) : Prop :=
  ∀ (x : Ticket) (p p' : Profile),
    probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p ∧
        Alive k (j + 4) x b ∧ lab k hn (j + 4) x hj4 b = p') ≤
      K p p' * probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p)

/-- Killing at date `j + c`: census regions on the left, alive buckets at `j` on the right. -/
def KillKernel {c : ℕ} (hj : j < 44) (hc : j + c < 44) (Kf : Profile → Profile → ℚ) : Prop :=
  ∀ (x : Ticket) (p' : Profile),
    ∑ H ∈ (regions k hn hc x).filter (fun H => regionLabel k hn hc x H = p'),
        regionWeight k hn hc x H ≤
      ∑ p ∈ grid n, Kf p p' *
        probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p)

theorem S0_eq (h0 : 0 < 44) (p : Profile) :
    S k hn h0 p = Load.unitCap k * avg (fun x : Ticket =>
      probability (fun b : Bucket n => lab k hn 0 x h0 b = p)) := by
  unfold S
  congr 2
  funext x
  congr 1
  funext b
  have a : Alive k 0 x b := ⟨h0, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  simp only [a, true_and]

theorem survivalStep {hj : j < 44} {hj4 : j + 4 < 44} {K : Profile → Profile → ℚ}
    (hK : SurvivalKernel k hn hj hj4 K) (p' : Profile) :
    S k hn hj4 p' ≤ ∑ p ∈ grid n, K p p' * S k hn hj p := by
  have pt : ∀ x : Ticket,
      probability (fun b : Bucket n => Alive k (j + 4) x b ∧ lab k hn (j + 4) x hj4 b = p') ≤
        ∑ p ∈ grid n, K p p' *
          probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p) := by
    intro x
    have split := probSplit (n := n)
      (fun b : Bucket n => Alive k (j + 4) x b ∧ lab k hn (j + 4) x hj4 b = p')
      (lab k hn j x hj) (fun b _ => lab_inGrid k hn hj b)
    rw [split]
    apply sum_le_sum
    intro p _
    refine le_trans (le_of_eq ?_) (hK x p p')
    unfold probability
    congr 1
    funext b
    unfold Masks.ind
    by_cases h4 : Alive k (j + 4) x b
    · have h0 : Alive k j x b := alive_mono h4
      simp only [h4, h0, true_and]
      by_cases e1 : lab k hn (j + 4) x hj4 b = p'
      · by_cases e2 : lab k hn j x hj b = p
        · simp only [e1, e2, and_self]
        · simp only [e1, e2, and_false, false_and]
      · simp only [e1, false_and, and_false]
    · simp only [h4, false_and, and_false]
  unfold S
  calc Load.unitCap k * avg (fun x : Ticket =>
        probability (fun b : Bucket n => Alive k (j + 4) x b ∧ lab k hn (j + 4) x hj4 b = p'))
      ≤ Load.unitCap k * avg (fun x : Ticket => ∑ p ∈ grid n, K p p' *
          probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p)) :=
        mul_le_mul_of_nonneg_left (avgMono pt) (Load.capPos _)
    _ = ∑ p ∈ grid n, K p p' * (Load.unitCap k * avg (fun x : Ticket =>
          probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p))) := by
        rw [avgSum, mul_sum]
        apply sum_congr rfl
        intro p _
        rw [avgTimes]
        ring

theorem killStep {c : ℕ} {hj : j < 44} {hc : j + c < 44} {Kf : Profile → Profile → ℚ}
    (hKf : KillKernel k hn hj hc Kf) (p' : Profile) :
    census k hn hc p' ≤ ∑ p ∈ grid n, Kf p p' * S k hn hj p := by
  unfold census S
  calc Load.unitCap k * avg (fun x : Ticket =>
        ∑ H ∈ (regions k hn hc x).filter (fun H => regionLabel k hn hc x H = p'),
          regionWeight k hn hc x H)
      ≤ Load.unitCap k * avg (fun x : Ticket => ∑ p ∈ grid n, Kf p p' *
          probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p)) :=
        mul_le_mul_of_nonneg_left (avgMono fun x => hKf x p') (Load.capPos _)
    _ = ∑ p ∈ grid n, Kf p p' * (Load.unitCap k * avg (fun x : Ticket =>
          probability (fun b : Bucket n => Alive k j x b ∧ lab k hn j x hj b = p))) := by
        rw [avgSum, mul_sum]
        apply sum_congr rfl
        intro p _
        rw [avgTimes]
        ring

/-! ### The fold: one matrix product -/

/-- `vec K m = K_{m-1} ⋯ K_0 S_0`, the survival vector pushed through `m` blocks. -/
def vec (K : ℕ → Profile → Profile → ℚ) : ℕ → Profile → ℚ
  | 0 => S k hn (j := 0) (by norm_num)
  | m + 1 => fun p' => ∑ p ∈ grid n, K m p p' * vec K m p

theorem S_le_vec (K : ℕ → Profile → Profile → ℚ) (nn : ∀ i p p', 0 ≤ K i p p') :
    ∀ (m : ℕ) (hm : 4 * m < 44),
      (∀ i (hi : 4 * i < 44) (hi4 : 4 * i + 4 < 44), i < m →
        SurvivalKernel k hn hi hi4 (K i)) →
      ∀ p, S k hn hm p ≤ vec k hn K m p
  | 0, _, _, p => le_rfl
  | m + 1, hm, hK, p' => by
    have hm0 : 4 * m < 44 := by omega
    have step := survivalStep k hn (hK m hm0 (by omega) (by omega)) p'
    have ih := S_le_vec K nn m hm0 (fun i hi hi4 lt => hK i hi hi4 (by omega))
    refine le_trans (le_of_eq ?_) (le_trans step ?_)
    · rfl
    · show _ ≤ ∑ p ∈ grid n, K m p p' * vec k hn K m p
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ih p) (nn m p p')

/-- Final theorem: the census at date `4 m + c` is bounded by `Kf K_{m-1} ⋯ K_0 S_0`. -/
theorem fold (K : ℕ → Profile → Profile → ℚ) (Kf : Profile → Profile → ℚ)
    (nn : ∀ i p p', 0 ≤ K i p p') (nnf : ∀ p p', 0 ≤ Kf p p')
    {m c : ℕ} (hm : 4 * m < 44) (hc : 4 * m + c < 44)
    (hK : ∀ i (hi : 4 * i < 44) (hi4 : 4 * i + 4 < 44), i < m →
      SurvivalKernel k hn hi hi4 (K i))
    (hKf : KillKernel k hn hm hc Kf) (p' : Profile) :
    census k hn hc p' ≤ ∑ p ∈ grid n, Kf p p' * vec k hn K m p :=
  le_trans (killStep k hn hKf p')
    (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (S_le_vec k hn K nn m hm hK p) (nnf p p'))

#print axioms S0_eq
#print axioms survivalStep
#print axioms killStep
#print axioms fold

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
