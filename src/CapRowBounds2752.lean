import SignLogCapPotential2752
import Uniform2752PhysPrefix
import Uniform2752MaskRows
import Uniform2752DigestRates
import Uniform2752FreshVisitAvg2

/-!
Generic stage-failure, bucket-overflow, and selection-rate bounds for the 15-payment
moving-limit signer (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §4,
`docs/reduction/Uniform2754WorkerThreeLogTermination2752.md` §6, and
`docs/reduction/VacuityAudit13_2752.md` §5.1).

This module contains no concrete image imports. It proves:
1. Selection/skip rate ceiling `1 - acceptance + j * lastMax ≤ u = 1 - 123456 / 10 ^ 10` for
   `j < 15`, and retry-rate ceiling `(1320465 / 10 ^ 11) * sumCapShare ≤ v = 98704 / 10 ^ 18`
   (as well as `acceptance * sumCapShare ≤ v`).
2. Root-child bucket-overflow bound `2 * m * (1 + 1 / m + 1 / 2 ^ 120) ^ c / 2 ^ 257` via
   adapted/i.i.d. exponential moments `𝔼[2 ^ X] ≤ (1 + p) ^ c`, Markov's inequality at `257`,
   low-120-bit residue density `pr (label120 m · = b) ≤ 1 / m + 1 / 2 ^ 120`, and upward
   `powUp` certificates `< [2 ^ (-111), 2 ^ (-112), 2 ^ (-79), 2 ^ (-74)]` for the four rows.
3. Arbitrary-offer `CarryPath.baseline` bound `baseline ℓ c m 14 ≤ (1 - hrate ℓ) ^ m + qr ℓ ^ 14`
   and the five-way stage partition `CappedFirstPass ℓ J B` (`oldShort`, `ovf`, `14` refusals,
   `newShort ≤ 1 / 8192`, `Ncap` offers all missing), yielding
   `pr B ≤ capShare ℓ` at `capShare = [1464148188, 2762775577, 3208758270, 39202061] / 10 ^ 18`,
   together with ` Placement` block lifting (`CapInside`, `CapFour`, `cap_frame_le`).
-/

namespace Uniform2752.CapRowBounds

open Finset
open scoped Classical BigOperators
open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.SignRetry (Decision retried exhausted)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open ShrincsGolfCandidate.Match
open Uniform2752.PhysPrefix (rnd le_rnd powUp pow_le_powUp hrate qr)
open Uniform2752.CountScreen (data layer newCT checked checks allDraws selectedDraws draw_rates)
open Uniform2753.CountScreen (missFraction missFraction_eq)
open Uniform2753.CountScreen.Rates (loss chance reject)
open Alias29.U2752.SignLogCapPotential (u v)

set_option autoImplicit false
set_option exponentiation.threshold 50000
set_option maxHeartbeats 1600000

/-! ### 1. Stage constants and top-level `(u, v)` arithmetic -/

/-- Original priced offer prefixes `[722181, 898520, 1090041, 1328199]`. -/
def Oold (ℓ : ℕ) : ℕ := (data ℓ).offers

/-- Enlarged offer caps `[1150000, 1100000, 1090041, 1328199]`. -/
def Ncap : ℕ → ℕ
  | 0 => 1150000
  | 1 => 1100000
  | ℓ => (data ℓ).offers

/-- Old-prefix shortage plus enlarged-list repeat allowances. -/
def Lcap : ℕ → ℚ
  | 0 => 39 / 2 ^ 36 + 1 / 2 ^ 79
  | 1 => 1 / 2 ^ 33 + 1 / 2 ^ 85
  | 2 => 1 / 2 ^ 38 + 1 / 2 ^ 86
  | _ => 1 / 2 ^ 44 + 1 / 2 ^ 86

/-- Root-child bucket-overflow allowances `[2 ^ (-111), 2 ^ (-112), 2 ^ (-79), 2 ^ (-74)]`. -/
def deltaCap : ℕ → ℚ
  | 0 => 1 / 2 ^ 111
  | 1 => 1 / 2 ^ 112
  | 2 => 1 / 2 ^ 79
  | _ => 1 / 2 ^ 74

/-- Enlarged join-shortage allowance (`1 / 8192` on owner and HT0, `0` on unchanged HT1/HT2). -/
def enlargedShortCap : ℕ → ℚ
  | 0 => 1 / 8192
  | 1 => 1 / 8192
  | _ => 0

/-- Tight per-row failure ceilings `F(N) + δ` in units of `10 ^ (-18)`. -/
def capShare : ℕ → ℚ
  | 0 => 1464148188 / 10 ^ 18
  | 1 => 2762775577 / 10 ^ 18
  | 2 => 3208758270 / 10 ^ 18
  | _ => 39202061 / 10 ^ 18

/-- Sum of the four capped stage failure ceilings (`7474884096 / 10 ^ 18`). -/
def sumCapShare : ℚ :=
  capShare 0 + (capShare 1 + (capShare 2 + capShare 3))

theorem loss_le_Lcap : ∀ ℓ < 4, loss ℓ ≤ Lcap ℓ := by
  decide +kernel

theorem capShare_nonneg (ℓ : ℕ) : 0 ≤ capShare ℓ := by
  rcases ℓ with _ | _ | _ | ℓ <;> simp [capShare] <;> norm_num

theorem sumCapShare_nonneg : 0 ≤ sumCapShare := by
  unfold sumCapShare
  positivity [capShare_nonneg 0, capShare_nonneg 1, capShare_nonneg 2, capShare_nonneg 3]

/-- Even with the rounded acceptance ceiling `1320465 / 10 ^ 11`, `(1320465 / 10 ^ 11) * sumCapShare ≤ v`. -/
theorem cap_mul_sumCapShare_le_v :
    (1320465 / 10 ^ 11 : ℚ) * sumCapShare ≤ v := by
  unfold sumCapShare capShare v
  decide +kernel

/-- Exact acceptance rate times `sumCapShare` fits `v = 98704 / 10 ^ 18`. -/
theorem acceptance_mul_sumCapShare_le_v :
    Digest.acceptance * sumCapShare ≤ v :=
  (mul_le_mul_of_nonneg_right Digest.caps.1 sumCapShare_nonneg).trans cap_mul_sumCapShare_le_v

/-- For any history of fewer than `15` failed payments, the physical skip probability bound
`1 - acceptance + j * lastMax` is at most `u = 1 - 123456 / 10 ^ 10`. -/
theorem skip_rate_le_u {j : ℕ} (hj : j < 15) :
    1 - Digest.acceptance + j * Digest.lastMax ≤ u := by
  have hfloor : (123456 / 10 ^ 10 : ℚ) ≤ Digest.floor j :=
    Digest.floor_le (by omega : j < 26)
  unfold Digest.floor at hfloor
  unfold u
  linarith

/-! ### 2. Root-child bucket overflow (`𝔼[2 ^ X] ≤ (1 + p) ^ c`, Markov at `257`, low-120-bit residue) -/

/-- Low 120 bits reduced modulo `m` (the root-child bucket label). -/
def label120 (m : ℕ) (w : BitVec 256) : ℕ :=
  (w.toNat % 2 ^ 120) % m

/-- On a uniform 256-bit word, any fixed residue modulo `m > 0` of the low 120 bits has
probability at most `1 / m + 1 / 2 ^ 120`. -/
theorem label120_pr_le {m : ℕ} (hm : 0 < m) (b : ℕ) :
    pr (fun w : BitVec 256 => label120 m w = b) ≤ (1 : ℝ) / m + 1 / 2 ^ 120 := by
  classical
  rw [pr_card]
  let S : Finset (BitVec 256) := univ.filter (fun w : BitVec 256 => label120 m w = b)
  let Q : ℕ := 2 ^ 120 / m + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  let encode : BitVec 256 → Fin (2 ^ 136) × Fin Q := fun w =>
    (⟨w.toNat / 2 ^ 120, by
        have hw := w.isLt
        omega⟩,
     ⟨(w.toNat % 2 ^ 120) / m, by
        have hlt : w.toNat % 2 ^ 120 < 2 ^ 120 := Nat.mod_lt _ (by positivity)
        have hle : (w.toNat % 2 ^ 120) / m ≤ 2 ^ 120 / m := Nat.div_le_div_right hlt.le
        exact Nat.lt_succ_of_le hle⟩)
  have hinj : Set.InjOn encode S := by
    intro w1 hw1 w2 hw2 heq
    have hb1 : (w1.toNat % 2 ^ 120) % m = b := (mem_filter.mp hw1).2
    have hb2 : (w2.toNat % 2 ^ 120) % m = b := (mem_filter.mp hw2).2
    have hq1 : w1.toNat / 2 ^ 120 = w2.toNat / 2 ^ 120 :=
      congrArg (fun p => p.1.val) heq
    have hq2 : (w1.toNat % 2 ^ 120) / m = (w2.toNat % 2 ^ 120) / m :=
      congrArg (fun p => p.2.val) heq
    have hlow : w1.toNat % 2 ^ 120 = w2.toNat % 2 ^ 120 := by
      have d1 := (Nat.div_add_mod (w1.toNat % 2 ^ 120) m).symm
      have d2 := (Nat.div_add_mod (w2.toNat % 2 ^ 120) m).symm
      rw [d1, d2, hq2, hb1, hb2]
    apply BitVec.eq_of_toNat_eq
    have t1 := (Nat.div_add_mod w1.toNat (2 ^ 120)).symm
    have t2 := (Nat.div_add_mod w2.toNat (2 ^ 120)).symm
    rw [t1, t2, hq1, hlow]
  have hcard : S.card ≤ Fintype.card (Fin (2 ^ 136) × Fin Q) := by
    simpa using Finset.card_le_card_of_injOn encode (fun _ _ => mem_univ _) hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hcard_bv : (Fintype.card (BitVec 256) : ℝ) = (2 : ℝ) ^ 136 * (2 : ℝ) ^ 120 := by
    rw [Fintype.card_bitVec]
    norm_num
  have hdiv_le : ((2 ^ 120 / m : ℕ) : ℝ) ≤ (2 : ℝ) ^ 120 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hm_pos]
    have hnat : (2 ^ 120 / m) * m ≤ 2 ^ 120 := Nat.div_mul_le_self _ _
    have hreal : (((2 ^ 120 / m) * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ 120 := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul] using hreal
  have hQ_real : (Q : ℝ) ≤ (2 : ℝ) ^ 120 / (m : ℝ) + 1 := by
    dsimp only [Q]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hS_real : (S.card : ℝ) ≤ (2 : ℝ) ^ 136 * ((2 : ℝ) ^ 120 / (m : ℝ) + 1) := by
    have hc : (S.card : ℝ) ≤ (2 : ℝ) ^ 136 * (Q : ℝ) := by
      exact_mod_cast hcard
    exact hc.trans (mul_le_mul_of_nonneg_left hQ_real (by positivity))
  change (S.card : ℝ) / (Fintype.card (BitVec 256) : ℝ) ≤ _
  rw [hcard_bv]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 136 * (2 : ℝ) ^ 120 := by positivity
  refine (div_le_div_of_nonneg_right hS_real hden_pos.le).trans_eq ?_
  have h136 : ((2 : ℝ) ^ 136) ≠ 0 := by positivity
  have h120 : ((2 : ℝ) ^ 120) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- Refreshing one coordinate `a` of a uniform function `ι → V` preserves expectations. -/
theorem ex_update {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
    (a : ι) (F : (ι → V) → ℝ) :
    (𝔼 f : ι → V, F f) = 𝔼 f : ι → V, 𝔼 v : V, F (Function.update f a v) := by
  classical
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [expect_comm]
  have e (v : V) :
      (𝔼 f : ι → V, F (Function.update f a v)) =
        (∑ f with f a = v, F f) / Fintype.card (ι → V) * Fintype.card V := by
    rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div]
    congr 1
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := {f : ι → V | f a = v})
      (g := fun f => Function.update f a v) (by simp), sum_mul]
    refine sum_congr rfl fun f hf => ?_
    have hf' : f a = v := (mem_filter.1 hf).2
    rw [sum_congr rfl (g := fun _ => F f) (fun k hk => by rw [(mem_filter.1 hk).2]),
      sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [← card_univ]
    refine card_nbij' (fun k => k a) (fun u => Function.update f a u) (by simp) ?_ ?_
      (fun u _ => by simp)
    · intro u _; simp [← hf']
    · intro k hk
      have := (mem_filter.1 hk).2
      rw [← this]; simp
  rw [Fintype.expect_eq_sum_div_card (fun v => 𝔼 f : ι → V, _),
    sum_congr rfl fun v _ => e v, ← sum_mul, mul_div_assoc, div_self hV, mul_one,
    ← sum_div, sum_fiberwise (s := univ) (g := fun f : ι → V => f a) (f := F),
    Fintype.expect_eq_sum_div_card]

private theorem expect_ite_eq_pr {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    (𝔼 x : Ω, if P x then (1 : ℝ) else 0) = pr P := by
  unfold pr
  refine expect_congr rfl fun x _ => ?_
  split_ifs <;> rfl

/-- One conditional exponential-moment step: if `G ≥ 0` does not depend on coordinate `a`
and `H` holds with conditional probability at most `p` under a fresh draw at `a`, then
`𝔼[G * 2 ^ 1_H] ≤ (1 + p) * 𝔼[G]`. -/
theorem exp2_step_le {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
    (a : ι) {G : (ι → V) → ℝ} (H : (ι → V) → Prop) {p : ℝ}
    (hG0 : ∀ f, 0 ≤ G f) (hG_inv : ∀ f v, G (Function.update f a v) = G f)
    (hH : ∀ f, pr (fun v : V => H (Function.update f a v)) ≤ p) :
    (𝔼 f : ι → V, G f * (2 : ℝ) ^ (if H f then (1 : ℕ) else 0)) ≤
      (1 + p) * 𝔼 f : ι → V, G f := by
  rw [ex_update a (fun f => G f * (2 : ℝ) ^ (if H f then (1 : ℕ) else 0))]
  have hinner (f : ι → V) :
      (𝔼 v : V, G (Function.update f a v) *
        (2 : ℝ) ^ (if H (Function.update f a v) then (1 : ℕ) else 0)) ≤
        G f * (1 + p) := by
    have hrew : (fun v : V => G (Function.update f a v) *
        (2 : ℝ) ^ (if H (Function.update f a v) then (1 : ℕ) else 0)) =
        fun v : V => G f * (1 + if H (Function.update f a v) then (1 : ℝ) else 0) := by
      funext v
      rw [hG_inv f v]
      by_cases hv : H (Function.update f a v)
      · simp only [hv, ↓reduceIte, pow_one]; ring
      · simp only [hv, ↓reduceIte, pow_zero, add_zero, mul_one]
    rw [hrew, ← mul_expect, expect_add_distrib, Fintype.expect_const]
    have hpr : (𝔼 v : V, if H (Function.update f a v) then (1 : ℝ) else 0) ≤ p := by
      rw [expect_ite_eq_pr (fun v : V => H (Function.update f a v))]
      exact hH f
    exact mul_le_mul_of_nonneg_left (by linarith) (hG0 f)
  refine (expect_le_expect fun f _ => hinner f).trans_eq ?_
  rw [← expect_mul, mul_comm]

/-- Newest-first adapted list of `(coordinate, hitEvent)` pairs: each head coordinate `a` is
unused by the tail events, and hits with conditional probability at most `p`. -/
inductive AdaptedSteps {ι V : Type} [DecidableEq ι] [Fintype V] (p : ℝ) :
    List (ι × ((ι → V) → Prop)) → Prop
  | nil : AdaptedSteps p []
  | cons (a : ι) (H : (ι → V) → Prop) (rest : List (ι × ((ι → V) → Prop)))
      (rate : ∀ f : ι → V, pr (fun v : V => H (Function.update f a v)) ≤ p)
      (unused : ∀ q ∈ rest, ∀ f v, q.2 (Function.update f a v) ↔ q.2 f)
      (tail : AdaptedSteps p rest) :
      AdaptedSteps p ((a, H) :: rest)

/-- Number of hit events in `steps` that hold on `f`. -/
noncomputable def hitCount {ι V : Type} (steps : List (ι × ((ι → V) → Prop)))
    (f : ι → V) : ℕ :=
  match steps with
  | [] => 0
  | (_, H) :: rest => (if H f then 1 else 0) + hitCount rest f

private theorem hitCount_update_eq {ι V : Type} [DecidableEq ι]
    {rest : List (ι × ((ι → V) → Prop))} {a : ι}
    (unused : ∀ q ∈ rest, ∀ f v, q.2 (Function.update f a v) ↔ q.2 f)
    (f : ι → V) (v : V) :
    hitCount rest (Function.update f a v) = hitCount rest f := by
  induction rest with
  | nil => rfl
  | cons q tail ih =>
    have hq := unused q (List.mem_cons_self ..) f v
    have htail := ih (fun q' hq' => unused q' (List.mem_cons_of_mem _ hq'))
    simp only [hitCount, htail]
    by_cases h : q.2 f
    · have h' : q.2 (Function.update f a v) := hq.mpr h
      simp [h, h']
    · have h' : ¬ q.2 (Function.update f a v) := fun hh => h (hq.mp hh)
      simp [h, h']

/-- Exponential moment bound `𝔼[2 ^ hitCount] ≤ (1 + p) ^ steps.length` for adapted steps. -/
theorem exp2_adapted_le {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
    {p : ℝ} (hp : 0 ≤ p) {steps : List (ι × ((ι → V) → Prop))}
    (had : AdaptedSteps p steps) :
    (𝔼 f : ι → V, (2 : ℝ) ^ hitCount steps f) ≤ (1 + p) ^ steps.length := by
  have h1p : 0 ≤ 1 + p := by linarith
  induction had with
  | nil =>
    simp [hitCount]
  | cons a H rest rate unused _ ih =>
    have hsplit (f : ι → V) :
        (2 : ℝ) ^ hitCount ((a, H) :: rest) f =
          ((2 : ℝ) ^ hitCount rest f) * (2 : ℝ) ^ (if H f then (1 : ℕ) else 0) := by
      simp only [hitCount, pow_add, mul_comm]
    simp_rw [hsplit]
    have hstep := exp2_step_le a (G := fun f => (2 : ℝ) ^ hitCount rest f) H
      (fun _ => by positivity)
      (fun f v => by rw [hitCount_update_eq unused f v])
      rate
    refine hstep.trans ?_
    simp only [List.length_cons, pow_succ']
    exact mul_le_mul_of_nonneg_left ih h1p

/-- Markov bound at threshold `257`: `pr (257 ≤ hitCount) ≤ (1 + p) ^ c / 2 ^ 257`. -/
theorem markov_adapted_257 {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
    {p : ℝ} (hp : 0 ≤ p) {c : ℕ} {steps : List (ι × ((ι → V) → Prop))}
    (had : AdaptedSteps p steps) (hlen : steps.length ≤ c) :
    pr (fun f : ι → V => 257 ≤ hitCount steps f) ≤ (1 + p) ^ c / (2 : ℝ) ^ 257 := by
  have hpoint (f : ι → V) :
      (if 257 ≤ hitCount steps f then (1 : ℝ) else 0) * (2 : ℝ) ^ 257 ≤
        (2 : ℝ) ^ hitCount steps f := by
    split_ifs with h
    · rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [zero_mul]
      positivity
  have hex : pr (fun f : ι → V => 257 ≤ hitCount steps f) * (2 : ℝ) ^ 257 ≤
      𝔼 f : ι → V, (2 : ℝ) ^ hitCount steps f := by
    rw [← expect_ite_eq_pr (fun f : ι → V => 257 ≤ hitCount steps f), expect_mul]
    exact expect_le_expect fun f _ => hpoint f
  rw [le_div_iff₀ (by positivity)]
  refine hex.trans ((exp2_adapted_le hp had).trans ?_)
  exact pow_le_pow_right₀ (by linarith) hlen

/-- Union bound over two root children (`Fin 2`) and `m` buckets (`Fin m`) for adapted steps. -/
theorem bucket_overflow_adapted_le {ι V : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [Nonempty V] {p : ℝ} (hp : 0 ≤ p) (m c : ℕ)
    (steps : Fin 2 → Fin m → List (ι × ((ι → V) → Prop)))
    (had : ∀ side b, AdaptedSteps p (steps side b))
    (hlen : ∀ side b, (steps side b).length ≤ c) :
    pr (fun f : ι → V => ∃ side : Fin 2, ∃ b : Fin m, 257 ≤ hitCount (steps side b) f) ≤
      2 * (m : ℝ) * (1 + p) ^ c / (2 : ℝ) ^ 257 := by
  let idx : Finset (Fin 2 × Fin m) := univ
  have hequiv : (fun f : ι → V => ∃ side : Fin 2, ∃ b : Fin m, 257 ≤ hitCount (steps side b) f) =
      (fun f : ι → V => ∃ sb ∈ idx, 257 ≤ hitCount (steps sb.1 sb.2) f) := by
    funext f
    simp [idx]
  rw [hequiv]
  refine (pr_exists idx (fun sb f => 257 ≤ hitCount (steps sb.1 sb.2) f)
    ((1 + p) ^ c / (2 : ℝ) ^ 257)
    (fun sb _ => markov_adapted_257 hp (had sb.1 sb.2) (hlen sb.1 sb.2))).trans_eq ?_
  have hcard : (idx.card : ℝ) = 2 * (m : ℝ) := by
    simp [idx]
  rw [hcard]
  ring

/-- Build `AdaptedSteps` from `c` distinct coordinates `slot : Fin c ↪ ι` testing a single-word
predicate `P : V → Prop` with `pr P ≤ p`. -/
private def iidSteps {ι V : Type} {c : ℕ} (slot : Fin c ↪ ι) (P : V → Prop) :
    List (ι × ((ι → V) → Prop)) :=
  (List.finRange c).map fun t => (slot t, fun f => P (f (slot t)))

private theorem iidSteps_adapted {ι V : Type} [DecidableEq ι] [Fintype V]
    {p : ℝ} {P : V → Prop} (hP : pr P ≤ p) :
    ∀ {c : ℕ} (L : List (Fin c)) (slot : Fin c ↪ ι),
      L.Nodup →
      AdaptedSteps p (L.map fun t => (slot t, fun f => P (f (slot t)))) := by
  intro c L slot hnodup
  induction L with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨hnotmem, hts⟩ := List.nodup_cons.mp hnodup
    refine .cons (slot t) (fun f => P (f (slot t))) _ ?_ ?_ (ih hts)
    · intro f
      simpa [Function.update_self] using hP
    · intro q hq f v
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hq
      have hne : slot t' ≠ slot t := fun he => hnotmem (slot.injective he ▸ ht')
      simp [Function.update_of_ne hne]

private theorem hitCount_map_eq_card {ι V : Type} [DecidableEq V]
    {c : ℕ} (slot : Fin c ↪ ι) (P : V → Prop) [DecidablePred P] (f : ι → V) :
    hitCount (iidSteps slot P) f = #{t : Fin c | P (f (slot t))} := by
  classical
  unfold iidSteps
  have aux : ∀ (L : List (Fin c)), L.Nodup →
      hitCount (L.map fun t => (slot t, fun g => P (g (slot t)))) f =
        (L.toFinset.filter (fun t => P (f (slot t)))).card := by
    intro L hnd
    induction L with
    | nil => simp [hitCount]
    | cons t ts ih =>
      obtain ⟨hnot, hts⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, hitCount, ih hts, List.toFinset_cons]
      have hnot_fs : t ∉ ts.toFinset := by simpa using hnot
      rw [Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (fun hm => hnot_fs (Finset.mem_filter.mp hm).1)]
        omega
      · omega
  have hfin : (List.finRange c).toFinset = (univ : Finset (Fin c)) := by
    ext t; simp
  rw [aux (List.finRange c) (List.nodup_finRange c), hfin]

/-- Direct i.i.d. root-child bucket-overflow bound on `ι → BitVec 256` for two root children of
capacity `c` (`slot : Fin 2 → Fin c ↪ ι`) and modulus `m > 0`:
`pr (∃ side < 2, ∃ b < m, 257 ≤ bucketCount) ≤ 2 * m * (1 + 1 / m + 1 / 2 ^ 120) ^ c / 2 ^ 257`. -/
theorem bucket_overflow_iid_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) (c : ℕ) (slot : Fin 2 → (Fin c ↪ ι)) :
    pr (fun f : ι → BitVec 256 =>
      ∃ side : Fin 2, ∃ b : Fin m,
        257 ≤ #{t : Fin c | label120 m (f (slot side t)) = b.val}) ≤
      2 * (m : ℝ) * (1 + ((1 : ℝ) / m + 1 / 2 ^ 120)) ^ c / (2 : ℝ) ^ 257 := by
  let p : ℝ := (1 : ℝ) / m + 1 / 2 ^ 120
  have hp0 : 0 ≤ p := by positivity
  let steps : Fin 2 → Fin m → List (ι × ((ι → BitVec 256) → Prop)) :=
    fun side b => iidSteps (slot side) (fun w => label120 m w = b.val)
  have heq : (fun f : ι → BitVec 256 =>
      ∃ side : Fin 2, ∃ b : Fin m,
        257 ≤ #{t : Fin c | label120 m (f (slot side t)) = b.val}) =
      (fun f : ι → BitVec 256 =>
        ∃ side : Fin 2, ∃ b : Fin m, 257 ≤ hitCount (steps side b) f) := by
    funext f
    simp only [steps, hitCount_map_eq_card]
  rw [heq]
  refine bucket_overflow_adapted_le hp0 m c steps ?_ ?_
  · intro side b
    exact iidSteps_adapted (c := c) (label120_pr_le hm b.val)
      (List.finRange c) (slot side) (List.nodup_finRange c)
  · intro side b
    simp [steps, iidSteps]

/-- Root-child moduli `[128, 124, 78, 90]` for rows `0..3` (Owner, HT0, HT1, HT2). -/
def rowMod : ℕ → ℕ
  | 0 => 128
  | 1 => 124
  | 2 => 78
  | _ => 90

/-- Root-child capacities `[12250, 11800, 9270, 10988]` for rows `0..3` (Owner, HT0, HT1, HT2). -/
def rowChildCap : ℕ → ℕ
  | 0 => 12250
  | 1 => 11800
  | 2 => 9270
  | _ => 10988

/-- Exact rational bucket-overflow bound `2 * m * (1 + 1 / m + 1 / 2 ^ 120) ^ c / 2 ^ 257`. -/
def deltaFormula (ℓ : ℕ) : ℚ :=
  2 * (rowMod ℓ : ℚ) * (1 + 1 / (rowMod ℓ : ℚ) + 1 / 2 ^ 120) ^ (rowChildCap ℓ) / 2 ^ 257

private theorem delta_powUp_cert : ∀ ℓ < 4,
    rowChildCap ℓ < 2 ^ 14 ∧
    0 ≤ (1 + 1 / (rowMod ℓ : ℚ) + 1 / 2 ^ 120) ∧
    2 * (rowMod ℓ : ℚ) *
      powUp 256 14 1 (1 + 1 / (rowMod ℓ : ℚ) + 1 / 2 ^ 120) (rowChildCap ℓ) / 2 ^ 257 <
      deltaCap ℓ := by
  decide +kernel

/-- All four bucket-overflow formulas lie strictly below `[2 ^ (-111), 2 ^ (-112), 2 ^ (-79), 2 ^ (-74)]`. -/
theorem deltaFormula_lt {ℓ : ℕ} (hℓ : ℓ < 4) :
    deltaFormula ℓ < deltaCap ℓ := by
  obtain ⟨hcap, hnn, hcert⟩ := delta_powUp_cert ℓ hℓ
  have hpow := pow_le_powUp 256 14 hnn hcap
  have hm_nonneg : (0 : ℚ) ≤ 2 * (rowMod ℓ : ℚ) := by
    have : (0 : ℚ) ≤ (rowMod ℓ : ℚ) := Nat.cast_nonneg _
    linarith
  have hle : deltaFormula ℓ ≤
      2 * (rowMod ℓ : ℚ) *
        powUp 256 14 1 (1 + 1 / (rowMod ℓ : ℚ) + 1 / 2 ^ 120) (rowChildCap ℓ) / 2 ^ 257 := by
    unfold deltaFormula
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hm_nonneg) (by positivity)
  exact hle.trans_lt hcert

/-- Combined i.i.d. root-child bucket-overflow corollary for row `ℓ < 4`:
`pr (...) ≤ deltaCap ℓ`. -/
theorem row_bucket_overflow_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {ℓ : ℕ} (hℓ : ℓ < 4) (slot : Fin 2 → (Fin (rowChildCap ℓ) ↪ ι)) :
    pr (fun f : ι → BitVec 256 =>
      ∃ side : Fin 2, ∃ b : Fin (rowMod ℓ),
        257 ≤ #{t : Fin (rowChildCap ℓ) | label120 (rowMod ℓ) (f (slot side t)) = b.val}) ≤
      (deltaCap ℓ : ℝ) := by
  have hm : 0 < rowMod ℓ := by rcases ℓ with _ | _ | _ | ℓ <;> simp [rowMod]
  refine (bucket_overflow_iid_le hm (rowChildCap ℓ) slot).trans ?_
  have hcast : 2 * (rowMod ℓ : ℝ) *
      (1 + ((1 : ℝ) / (rowMod ℓ : ℝ) + 1 / 2 ^ 120)) ^ (rowChildCap ℓ) / (2 : ℝ) ^ 257 =
      (deltaFormula ℓ : ℝ) := by
    unfold deltaFormula
    push_cast
    ring
  rw [hcast]
  exact (Rat.cast_lt (K := ℝ)).mpr (deltaFormula_lt hℓ) |>.le

/-! ### 3. General `m`-offer `CarryPath.baseline` bound & five-way `CappedFirstPass` -/

private theorem hrate_eq_chance : ∀ ℓ < 4, hrate ℓ = chance (data ℓ).screened := by
  decide +kernel

private theorem reject_le_qr : ∀ ℓ < 4,
    0 ≤ reject (data ℓ).nx (data ℓ).screened ∧
      reject (data ℓ).nx (data ℓ).screened ≤ qr ℓ := by
  decide +kernel

/-- At any offer count `m` and valid carry `c < newCT ℓ`, strict `CarryPath.baseline ℓ c m 14`
is bounded by `(1 - hrate ℓ) ^ m + qr ℓ ^ 14`. -/
theorem baseline_le_pow {ℓ c : ℕ} (hℓ : ℓ < 4) (hc : c < newCT ℓ) (m : ℕ) :
    CarryPath.baseline ℓ c m 14 ≤ (1 - hrate ℓ) ^ m + qr ℓ ^ 14 := by
  have hm : CarryPath.offered ℓ c = OfferScan.matching CarryPath.low ℓ c := by
    ext x
    rw [CarryPath.offered, OfferScan.matching, OfferScan.takeSet, mem_filter, mem_filter,
      CountScreen.Draw.offer_iff hℓ]
    rfl
  have hs : CarryPath.selected ℓ c = OfferScan.screened CarryPath.low ℓ c := by
    ext x
    rw [CarryPath.selected, OfferScan.screened, OfferScan.takeSet, mem_filter, mem_filter]
    unfold CarryPath.strict
    rw [CountScreen.Draw.selected_iff hℓ]
    rfl
  have hn : 0 < (layer ℓ).words.card := by
    obtain ⟨p, a, b, _⟩ := checks ℓ hℓ
    rw [(CountScreen.counts hℓ).1]
    exact p.trans_le (a.trans b)
  have pos : 0 < (allDraws (layer ℓ) (newCT ℓ) c).card := by
    rw [allDraws, Uniform2753.CountScreen.draws_card hn hc
      (CountScreen.carry_room hℓ).2.2.le (Subset.refl _), card_range]
    exact Nat.mul_pos (by decide) hn
  have incl : selectedDraws (layer ℓ) (newCT ℓ) c ⊆ allDraws (layer ℓ) (newCT ℓ) c := by
    intro x hx
    obtain ⟨inRange, cutoff, carry, rank⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨inRange, cutoff, carry, (mem_filter.mp rank).1⟩
  have hmiss := OfferScan.miss_bound CarryPath.uniform_low
    (hit := allDraws (layer ℓ) (newCT ℓ) c)
    (by unfold allDraws; exact filter_subset _ _) incl pos m 14
  unfold CarryPath.baseline
  rw [hm, hs]
  refine hmiss.trans ?_
  obtain ⟨hp, hq⟩ := draw_rates hc (checked ℓ hℓ) (checks ℓ hℓ)
  dsimp only [newCT] at hp hq ⊢
  rw [missFraction_eq, missFraction_eq, hp, hq, ← hrate_eq_chance ℓ hℓ]
  obtain ⟨hrej0, hrej_le⟩ := reject_le_qr ℓ hℓ
  exact add_le_add le_rfl (pow_le_pow_left₀ hrej0 hrej_le 14)

private theorem cap_stage_cert : ∀ ℓ < 4,
    0 ≤ 1 - hrate ℓ ∧ 1 - hrate ℓ ≤ 1 ∧
    Oold ℓ < 2 ^ 21 ∧ Ncap ℓ < 2 ^ 21 ∧
    Lcap ℓ + deltaCap ℓ +
      powUp 256 21 1 (1 - hrate ℓ) (Ncap ℓ) +
      enlargedShortCap ℓ * powUp 256 21 1 (1 - hrate ℓ) (Oold ℓ) +
      qr ℓ ^ 14 ≤ capShare ℓ := by
  decide +kernel

/-- Tight `10 ^ (-18)` stage inequality for all four rows `ℓ < 4`. -/
theorem cap_stage_bound {ℓ : ℕ} (hℓ : ℓ < 4) :
    (Lcap ℓ : ℝ) + (deltaCap ℓ : ℝ) +
      ((1 - hrate ℓ : ℚ) : ℝ) ^ (Ncap ℓ) +
      (enlargedShortCap ℓ : ℝ) * ((1 - hrate ℓ : ℚ) : ℝ) ^ (Oold ℓ) +
      (qr ℓ : ℝ) ^ 14 ≤ (capShare ℓ : ℝ) := by
  obtain ⟨h0, _, hO, hN, hcert⟩ := cap_stage_cert ℓ hℓ
  have pN := pow_le_powUp 256 21 h0 hN
  have pO := pow_le_powUp 256 21 h0 hO
  have hg0 : 0 ≤ enlargedShortCap ℓ := by rcases ℓ with _ | _ | _ | ℓ <;> unfold enlargedShortCap <;> norm_num
  have hrat : Lcap ℓ + deltaCap ℓ + (1 - hrate ℓ) ^ (Ncap ℓ) +
      enlargedShortCap ℓ * (1 - hrate ℓ) ^ (Oold ℓ) + qr ℓ ^ 14 ≤ capShare ℓ := by
    have hmO := mul_le_mul_of_nonneg_left pO hg0
    linarith
  have hcast := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hcast ⊢
  exact hcast

/-- Five-way stage failure witness on `J → Ans` for row `ℓ < 4`:
(1) `oldShort` (`≤ Lcap ℓ`), (2) `¬ oldShort ∧ ovf` (`≤ deltaCap ℓ`), (3) 14 matching refusals,
(4) `¬ oldShort ∧ ¬ ovf ∧ newShort` (`≤ enlargedShortCap ℓ`, with `≥ Oold ℓ` offers), and
(5) `¬ oldShort ∧ ¬ ovf ∧ ¬ newShort` (`≥ Ncap ℓ` offers). -/
structure CappedFirstPass (ℓ : ℕ) (J : Type) [Fintype J] [DecidableEq J]
    (B : (J → Ans) → Prop) where
  sp : Reuse.Mask.DrawSplit J
  oldShort : (sp.N → Ans) → Prop
  ovf : (sp.N → Ans) → Prop
  newShort : (sp.N → Ans) → Prop
  nOffers : (sp.N → Ans) → ℕ
  pairs : ∀ p, ¬ oldShort p → ¬ ovf p → (Fin (nOffers p) ↪ Fin (2 ^ 256))
  State : Type
  policy : (sp.N → Ans) → CarryPath.Policy ℓ State
  init : ∀ p (h1 : ¬ oldShort p) (h2 : ¬ ovf p), CarryPath.Outside (pairs p h1 h2) → State
  first : ∀ v (h1 : ¬ oldShort (sp.equiv v).1) (h2 : ¬ ovf (sp.equiv v).1), B v →
    CarryPath.stops (pairs (sp.equiv v).1 h1 h2) (policy (sp.equiv v).1)
      (init (sp.equiv v).1 h1 h2) (sp.equiv v).2
  old_le : pr oldShort ≤ (Lcap ℓ : ℝ)
  ovf_le : pr (fun p => ¬ oldShort p ∧ ovf p) ≤ (deltaCap ℓ : ℝ)
  new_le : pr (fun p => ¬ oldShort p ∧ ¬ ovf p ∧ newShort p) ≤ (enlargedShortCap ℓ : ℝ)
  offers_old : ∀ p, ¬ oldShort p → ¬ ovf p → Oold ℓ ≤ nOffers p
  offers_new : ∀ p, ¬ oldShort p → ¬ ovf p → ¬ newShort p → Ncap ℓ ≤ nOffers p

/-- Convenience constructor for `CappedFirstPass` using `Reuse.Mask.unitPolicy ℓ (carry p)`. -/
def CappedFirstPass.ofUnit {ℓ : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {B : (J → Ans) → Prop}
    (sp : Reuse.Mask.DrawSplit J)
    (oldShort ovf newShort : (sp.N → Ans) → Prop)
    (nOffers : (sp.N → Ans) → ℕ)
    (pairs : ∀ p, ¬ oldShort p → ¬ ovf p → (Fin (nOffers p) ↪ Fin (2 ^ 256)))
    (carry : (sp.N → Ans) → Fin (newCT ℓ))
    (first : ∀ v (h1 : ¬ oldShort (sp.equiv v).1) (h2 : ¬ ovf (sp.equiv v).1), B v →
      exhausted (Reuse.Mask.unitPolicy ℓ (carry (sp.equiv v).1)).step (nOffers (sp.equiv v).1) 14 ()
        (fun t => BitVec.ofFin ((sp.equiv v).2 (pairs (sp.equiv v).1 h1 h2 t))) = true)
    (old_le : pr oldShort ≤ (Lcap ℓ : ℝ))
    (ovf_le : pr (fun p => ¬ oldShort p ∧ ovf p) ≤ (deltaCap ℓ : ℝ))
    (new_le : pr (fun p => ¬ oldShort p ∧ ¬ ovf p ∧ newShort p) ≤ (enlargedShortCap ℓ : ℝ))
    (offers_old : ∀ p, ¬ oldShort p → ¬ ovf p → Oold ℓ ≤ nOffers p)
    (offers_new : ∀ p, ¬ oldShort p → ¬ ovf p → ¬ newShort p → Ncap ℓ ≤ nOffers p) :
    CappedFirstPass ℓ J B where
  sp := sp
  oldShort := oldShort
  ovf := ovf
  newShort := newShort
  nOffers := nOffers
  pairs := pairs
  State := Unit
  policy p := Reuse.Mask.unitPolicy ℓ (carry p)
  init _ _ _ _ := ()
  first := first
  old_le := old_le
  ovf_le := ovf_le
  new_le := new_le
  offers_old := offers_old
  offers_new := offers_new

/-- Main per-row bound: a `CappedFirstPass ℓ J B` implies `pr B ≤ capShare ℓ`. -/
theorem CappedFirstPass.bound {ℓ : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {B : (J → Ans) → Prop} (fp : CappedFirstPass ℓ J B) (hℓ : ℓ < 4) :
    pr B ≤ (capShare ℓ : ℝ) := by
  have hc0 : 0 < newCT ℓ := (CountScreen.Draw.widths ℓ hℓ).2.2.2.2.1
  obtain ⟨hmiss0, hmiss1, _⟩ := cap_stage_cert ℓ hℓ
  have hc_real0 : (0 : ℝ) ≤ ((1 - hrate ℓ : ℚ) : ℝ) := by exact_mod_cast hmiss0
  have hc_real1 : ((1 - hrate ℓ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hmiss1
  let c : ℝ := ((1 - hrate ℓ : ℚ) : ℝ)
  let q14 : ℝ := (qr ℓ : ℝ) ^ 14
  rw [← pr_equiv fp.sp.equiv.symm]
  unfold pr
  rw [ex_prod]
  have hper_prefix (p : fp.sp.N → Ans) :
      (𝔼 d : CarryPath.Table (2 ^ 256),
        if B (fp.sp.equiv.symm (p, d)) then (1 : ℝ) else 0) ≤
        (if fp.oldShort p then (1 : ℝ) else 0) +
        (if ¬ fp.oldShort p ∧ fp.ovf p then (1 : ℝ) else 0) +
        c ^ (Ncap ℓ) +
        (if ¬ fp.oldShort p ∧ ¬ fp.ovf p ∧ fp.newShort p then (1 : ℝ) else 0) * c ^ (Oold ℓ) +
        q14 := by
    have hcN0 : 0 ≤ c ^ (Ncap ℓ) := pow_nonneg hc_real0 _
    have hcO0 : 0 ≤ c ^ (Oold ℓ) := pow_nonneg hc_real0 _
    have hq0 : 0 ≤ q14 := by positivity
    by_cases h1 : fp.oldShort p
    · have hle1 : (𝔼 d : CarryPath.Table (2 ^ 256),
          if B (fp.sp.equiv.symm (p, d)) then (1 : ℝ) else 0) ≤ 1 :=
        pr_le_one (fun d => B (fp.sp.equiv.symm (p, d)))
      simp only [h1, not_true_eq_false, false_and, if_true, if_false, zero_mul, add_zero]
      linarith
    · by_cases h2 : fp.ovf p
      · have hle1 : (𝔼 d : CarryPath.Table (2 ^ 256),
            if B (fp.sp.equiv.symm (p, d)) then (1 : ℝ) else 0) ≤ 1 :=
          pr_le_one (fun d => B (fp.sp.equiv.symm (p, d)))
        simp only [h1, h2, not_false_eq_true, not_true_eq_false, true_and, false_and,
          if_true, if_false, zero_mul, add_zero, zero_add]
        linarith
      · have hscan : pr (fun d : CarryPath.Table (2 ^ 256) => B (fp.sp.equiv.symm (p, d))) ≤
            c ^ (fp.nOffers p) + q14 := by
          have hcov : ∀ d : CarryPath.Table (2 ^ 256), B (fp.sp.equiv.symm (p, d)) →
              CarryPath.stops (fp.pairs p h1 h2) (fp.policy p).signer (fp.init p h1 h2) d := by
            intro d hB
            let v := fp.sp.equiv.symm (p, d)
            have hv : fp.sp.equiv v = (p, d) := fp.sp.equiv.apply_symm_apply (p, d)
            have hfirst : ∀ (q : (fp.sp.N → Ans) × CarryPath.Table (2 ^ 256)),
                fp.sp.equiv v = q →
                ∀ (hq1 : ¬ fp.oldShort q.1) (hq2 : ¬ fp.ovf q.1),
                CarryPath.stops (fp.pairs q.1 hq1 hq2) (fp.policy q.1) (fp.init q.1 hq1 hq2) q.2 := by
              rintro _ rfl hq1 hq2
              exact fp.first v hq1 hq2 hB
            exact (fp.policy p).stops_strict _ _ _ _ (hfirst (p, d) hv h1 h2)
          refine (pr_mono hcov).trans ?_
          rw [CarryPath.signer_probability hℓ hc0 (fp.pairs p h1 h2) (fp.policy p) (fp.init p h1 h2)]
          have hbase := (Rat.cast_le (K := ℝ)).mpr (baseline_le_pow hℓ hc0 (fp.nOffers p))
          simpa only [c, q14, Rat.cast_add, Rat.cast_pow] using hbase
        change pr (fun d : CarryPath.Table (2 ^ 256) => B (fp.sp.equiv.symm (p, d))) ≤ _
        by_cases h3 : fp.newShort p
        · have hpow : c ^ (fp.nOffers p) ≤ c ^ (Oold ℓ) :=
            pow_le_pow_of_le_one hc_real0 hc_real1 (fp.offers_old p h1 h2)
          simp only [h1, h2, h3, not_false_eq_true, and_false, and_self, if_false, if_true,
            one_mul, zero_add]
          linarith
        · have hpow : c ^ (fp.nOffers p) ≤ c ^ (Ncap ℓ) :=
            pow_le_pow_of_le_one hc_real0 hc_real1 (fp.offers_new p h1 h2 h3)
          simp only [h1, h2, h3, not_false_eq_true, and_false, if_false,
            zero_mul, add_zero, zero_add]
          linarith
  refine (expect_le_expect fun p _ => hper_prefix p).trans ?_
  simp only [expect_add_distrib, ← expect_mul, Fintype.expect_const]
  have hold : (𝔼 p : fp.sp.N → Ans, if fp.oldShort p then (1 : ℝ) else 0) ≤ (Lcap ℓ : ℝ) := by
    rw [expect_ite_eq_pr fp.oldShort]
    exact fp.old_le
  have hovf : (𝔼 p : fp.sp.N → Ans, if ¬ fp.oldShort p ∧ fp.ovf p then (1 : ℝ) else 0) ≤
      (deltaCap ℓ : ℝ) := by
    rw [expect_ite_eq_pr (fun p : fp.sp.N → Ans => ¬ fp.oldShort p ∧ fp.ovf p)]
    exact fp.ovf_le
  have hnew0 : (𝔼 p : fp.sp.N → Ans,
      if ¬ fp.oldShort p ∧ ¬ fp.ovf p ∧ fp.newShort p then (1 : ℝ) else 0) ≤
      (enlargedShortCap ℓ : ℝ) := by
    rw [expect_ite_eq_pr (fun p : fp.sp.N → Ans => ¬ fp.oldShort p ∧ ¬ fp.ovf p ∧ fp.newShort p)]
    exact fp.new_le
  have hnew : (𝔼 p : fp.sp.N → Ans,
      if ¬ fp.oldShort p ∧ ¬ fp.ovf p ∧ fp.newShort p then (1 : ℝ) else 0) * c ^ (Oold ℓ) ≤
      (enlargedShortCap ℓ : ℝ) * c ^ (Oold ℓ) :=
    mul_le_mul_of_nonneg_right hnew0 (pow_nonneg hc_real0 _)
  have hstage := cap_stage_bound hℓ
  dsimp only [c, q14] at hnew ⊢
  linarith

/-! ### 4. Placement block-lifting and 4-stage `sumCapShare` retry averaging -/

private noncomputable def capPull {D : Finset Query} {J : Type} [Fintype J] [DecidableEq J]
    (L : Set D) (old : D → Ans) (p : Placement D J) : Placement D J where
  pick x := p.pick (Refresh.paint L old x)
  fixed := by
    intro x y same
    apply p.fixed
    intro d out
    unfold Refresh.paint
    split
    · rfl
    · exact same d out

private theorem capCommute {D : Finset Query} {J : Type} [Fintype J] [DecidableEq J]
    (L : Set D) (old : D → Ans) (p : Placement D J) (x : D → Ans) (y : J → Ans)
    (away : ∀ j, p.pick (Refresh.paint L old x) j ∉ L) :
    Refresh.paint L old ((capPull L old p).install x y) =
      p.install (Refresh.paint L old x) y := by
  funext d
  by_cases hit : ∃ j, p.pick (Refresh.paint L old x) j = d
  · obtain ⟨j, rfl⟩ := hit
    rw [p.fresh, Refresh.paintNew L old _
      (show p.pick (Refresh.paint L old x) j ∈ Lᶜ from away j)]
    exact (capPull L old p).fresh x y j
  have out : ¬ ∃ j, (capPull L old p).pick x j = d := hit
  have miss : p.install (Refresh.paint L old x) y d =
      Refresh.paint L old x d := dif_neg hit
  rw [miss]
  unfold Refresh.paint
  split
  · rfl
  · exact dif_neg out

/-- Block-placement wrapper bounding a table event `B : (D → Ans) → Prop` on an unlocked
coordinate block `Site` by `capShare i.val`. -/
structure CapInside {D : Finset Query} (L : Set D) (old : D → Ans)
    (i : Fin 4) (B : (D → Ans) → Prop) where
  Site : Type
  finite : Fintype Site
  eq : DecidableEq Site
  place : Placement D Site
  away : ∀ x (j : Site), place.pick (Refresh.paint L old x) j ∉ L
  row : ∀ w : D → Ans,
    @CappedFirstPass i.val Site finite eq
      (fun y => B (place.install (Refresh.paint L old w) y))

theorem CapInside.bound {D : Finset Query} {L : Set D} {old : D → Ans}
    {i : Fin 4} {B : (D → Ans) → Prop}
    (ins : CapInside L old i B) :
    pr (fun w : D → Ans => B (Refresh.paint L old w)) ≤ (capShare i.val : ℝ) := by
  let _ := ins.finite
  let _ := ins.eq
  let q := capPull L old ins.place
  let e : Equiv.Perm ((D → Ans) × (ins.Site → Ans)) :=
    ⟨q.exchange, q.exchange, q.involutive, q.involutive⟩
  rw [← pr_fst (Ω' := ins.Site → Ans), ← pr_equiv e]
  apply pr_prod_le
  intro w
  have heq : (fun y : ins.Site → Ans => B (Refresh.paint L old (q.install w y))) =
      (fun y : ins.Site → Ans => B (ins.place.install (Refresh.paint L old w) y)) :=
    funext fun y => congrArg B (capCommute L old ins.place w y (ins.away w))
  change pr (fun y : ins.Site → Ans => B (Refresh.paint L old (q.install w y))) ≤ _
  rw [heq]
  exact (ins.row w).bound i.isLt

/-- Four-stage union bound at `capShare` (`pr E ≤ sumCapShare`). -/
structure CapFour {Ω : Type} [Fintype Ω] (E : Ω → Prop) where
  bad : Fin 4 → Ω → Prop
  cover : ∀ w, E w → bad 0 w ∨ bad 1 w ∨ bad 2 w ∨ bad 3 w
  bound : ∀ i : Fin 4, pr (bad i) ≤ (capShare i.val : ℝ)

theorem CapFour.le {Ω : Type} [Fintype Ω] {E : Ω → Prop} (a : CapFour E) :
    pr E ≤ (sumCapShare : ℝ) := by
  refine (pr_mono a.cover).trans ?_
  unfold sumCapShare
  push_cast
  refine (pr_or _ _).trans (add_le_add (a.bound 0) ?_)
  refine (pr_or _ _).trans (add_le_add (a.bound 1) ?_)
  exact (pr_or _ _).trans (add_le_add (a.bound 2) (a.bound 3))

/-- Frame-retry expectation bound against `v = 98704 / 10 ^ 18` (rational form) when every
selected place's retry event is bounded by `sumCapShare`. -/
theorem cap_frame_le_rat {Pl Ω H : Type} [Fintype Ω] [Nonempty Ω]
    (S : BitVec 256 → Option Pl)
    (accepted : pr (fun a => ∃ p, S a = some p) ≤ ((1320465 / 10 ^ 11 : ℚ) : ℝ))
    (frame : BitVec 256 × Ω → Decision H)
    (selected : ∀ a w, retried (frame (a, w)) = 1 → ∃ p, S a = some p)
    (fresh : ∀ a p, S a = some p →
      pr (fun w => retried (frame (a, w)) = 1) ≤ (sumCapShare : ℝ)) :
    (𝔼 o : BitVec 256 × Ω, retried (frame o)) ≤ v := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [GiveUp.Avg2.mean_eq_pr]
  have hpoint (a : BitVec 256) :
      pr (fun w => retried (frame (a, w)) = 1) ≤
        (if ∃ p, S a = some p then (1 : ℝ) else 0) * (sumCapShare : ℝ) := by
    by_cases hs : ∃ p, S a = some p
    · rw [if_pos hs, one_mul]
      obtain ⟨p, hp⟩ := hs
      exact fresh a p hp
    · rw [if_neg hs, zero_mul]
      have hnone (w : Ω) : ¬ retried (frame (a, w)) = 1 := fun hr => hs (selected a w hr)
      simp [pr, hnone]
  have hprod : pr (fun o : BitVec 256 × Ω => retried (frame o) = 1) ≤
      pr (fun a => ∃ p, S a = some p) * (sumCapShare : ℝ) := by
    unfold pr
    rw [ex_prod, expect_mul]
    exact expect_le_expect fun a _ => hpoint a
  refine hprod.trans ?_
  have hsum_nn : (0 : ℝ) ≤ (sumCapShare : ℝ) := Rat.cast_nonneg.mpr sumCapShare_nonneg
  refine (mul_le_mul_of_nonneg_right accepted hsum_nn).trans ?_
  have hv := (Rat.cast_le (K := ℝ)).mpr cap_mul_sumCapShare_le_v
  simpa only [Rat.cast_mul] using hv

/-- Real-valued frame-retry expectation bound against `(v : ℝ)`. -/
theorem cap_frame_le {Pl Ω H : Type} [Fintype Ω] [Nonempty Ω]
    (S : BitVec 256 → Option Pl)
    (accepted : pr (fun a => ∃ p, S a = some p) ≤ ((1320465 / 10 ^ 11 : ℚ) : ℝ))
    (frame : BitVec 256 × Ω → Decision H)
    (selected : ∀ a w, retried (frame (a, w)) = 1 → ∃ p, S a = some p)
    (fresh : ∀ a p, S a = some p →
      pr (fun w => retried (frame (a, w)) = 1) ≤ (sumCapShare : ℝ)) :
    (𝔼 o : BitVec 256 × Ω, (retried (frame o) : ℝ)) ≤ (v : ℝ) := by
  rw [FreshRetry.frame_mean]
  exact Rat.cast_le.mpr (cap_frame_le_rat S accepted frame selected fresh)

#print axioms loss_le_Lcap
#print axioms capShare_nonneg
#print axioms sumCapShare_nonneg
#print axioms cap_mul_sumCapShare_le_v
#print axioms acceptance_mul_sumCapShare_le_v
#print axioms skip_rate_le_u
#print axioms label120_pr_le
#print axioms ex_update
#print axioms exp2_step_le
#print axioms exp2_adapted_le
#print axioms markov_adapted_257
#print axioms bucket_overflow_adapted_le
#print axioms bucket_overflow_iid_le
#print axioms deltaFormula_lt
#print axioms row_bucket_overflow_le
#print axioms baseline_le_pow
#print axioms cap_stage_bound
#print axioms CappedFirstPass.bound
#print axioms CapInside.bound
#print axioms CapFour.le
#print axioms cap_frame_le_rat
#print axioms cap_frame_le

end Uniform2752.CapRowBounds
