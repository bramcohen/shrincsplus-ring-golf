import ReaderGrid2752

set_option Elab.async false

/-! R9 residual bounds (`PlayerResidual2752.md` §§3–6, `ReaderGuards2752.md` §4,
`Uniform2754WorkerThreeReaderLinks.md` §§3–5, `Uniform2754WorkerThreeNonceRisk.md` §1).

* `hitMid_iff_mid`, `ind_hitMid_le_middleCount`: `HitMid` of `ReaderGrid2752` is `Mid` of
  `Uniform2752PlayerResidual`, and on usable copies `ind (∃ i < N, HitMid … i) ≤ middleCount … N`,
  discharging `hM` at `M = middleCount`.
* `hKb` (`kc_unusable_le`, `kc_usable_le`, `hKb_of_markers`): per-exterior projected-marker bound
  `119808 * ∑ Kc ≤ ∑ star + 119808 * ∑ M + 3115008 * 2^40 * H^2 * ind (¬ Us ω)`, from the
  `(2^40, 26)` sign/launch injection off usability and the disjoint `3115008`-`Star` interval +
  injective `Mid`-slot partition on usability.
* `hLb` (`card_target2_le`, `card_target3_le`, `linked_scalar_bound`, `tape_linked_sum`, `hL_of_tapes`):
  exact 256-bit target cardinalities (`h₂ = 4m`, `h₃ = 5f + 6f²`), adaptive `Equiv.piSplitAt`
  filtration bounds on `Tp N` covering fresh nonterminal target matches and all four out-of-order
  2-stage and 3-stage cases (`v < u`, `w < v`, `v < w < u`, `v < u < w`) without a third time
  factor, proving `N f² + C(N, 2) f² (h₂ + 3h₃) ≤ 6 N f²` for `N ≤ 2^127`.
* `hIb` (`hI_of_vp_fibers`): `V_p`-deletion projection integration over places `p` outside a bad set
  of density `≤ 2⁻¹⁵⁰⁰` with conditional repeat rate `≤ 119808 · floorQ`.
* `installedPath2752_pop`, `installedPath2752_gates_pop`: `installedPath2752` /
  `installedPath2752_gates` consuming the population-summed `hI_pop` and `hL_pop` (where the tape
  `d` and `V_p` vary across `Ω₀`, as in `ReaderGuards2752.md` §4 and `residual_sum`) alongside
  per-exterior `hKb`, yielding the identical `GridBounds.path` conclusion.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Carbon2ReaderResidualSync
open ShrincsGolf Finset
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel
open _root_.Alias29.TableRun
open _root_.Alias29.Contest
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 550

variable {sz : Sizes} {K : Type}

/-! ### `HitMid` vs `middleCount` -/

theorem hitMid_iff_mid (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool)
    (d : Tp n) {V : Type} (M : MData V) (hid : History sz → V → Prop) (i : ℕ) :
    HitMid Δ x t d M hid i ↔ Mid ((schema Δ).service d) t x M hid i := by
  constructor
  · rintro ⟨q, k, es, rel, r, hz, cn, dc, hit⟩
    exact ⟨q, es, r, ⟨k, rel, hz⟩, cn, dc, hit⟩
  · rintro ⟨q, es, r, ⟨k, rel, hz⟩, cn, dc, hit⟩
    exact ⟨q, k, es, rel, r, hz, cn, dc, hit⟩

theorem ind_hitMid_le_middleCount (Δ : Deep sz K) (x : K × Coord → Label) {N : ℕ}
    (t : Raw sz Bool) (d : Tp N) {V : Type} (M : MData V) (hid : History sz → V → Prop)
    {Usable : Prop} (hu : Usable) :
    ind (∃ i < N, HitMid Δ x t d M hid i) ≤
      middleCount ((schema Δ).service d) t x M hid Usable N := by
  by_cases h : ∃ i < N, HitMid Δ x t d M hid i
  · rw [ind_one h]
    obtain ⟨i, hi, hm⟩ := h
    have hmid : Usable ∧ Mid ((schema Δ).service d) t x M hid i :=
      ⟨hu, (hitMid_iff_mid Δ x t d M hid i).mp hm⟩
    have h1 : (1 : ℚ) = ind (Usable ∧ Mid ((schema Δ).service d) t x M hid (⟨i, hi⟩ : Fin N).val) :=
      (ind_one hmid).symm
    rw [h1]
    exact single_le_sum (fun j _ => ind_nn _) (mem_univ (⟨i, hi⟩ : Fin N))
  · unfold ind
    rw [if_neg h]
    exact sum_nonneg fun j _ => ind_nn _

/-! ### Marker count bound `hKb` (PlayerResidual §3) -/

def kcOf {P : Type} [Fintype P] (Pp : P → Prop) : ℚ :=
  ∑ p : P, ind (Pp p)

theorem kcOf_eq_card {P : Type} [Fintype P] (Pp : P → Prop) :
    kcOf Pp = (Fintype.card {p : P // Pp p} : ℚ) := by
  unfold kcOf ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Pp p <;> simp [hp]

theorem kc_unusable_le {P : Type} [Fintype P] (Pp : P → Prop)
    (ord : {p : P // Pp p} → Fin (2^40) × Fin 26) (inj : Function.Injective ord) :
    119808 * kcOf Pp ≤ 3115008 * 2^40 := by
  rw [kcOf_eq_card]
  have hc : Fintype.card {p : P // Pp p} ≤ 2^40 * 26 := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective ord inj
  have hq : (Fintype.card {p : P // Pp p} : ℚ) ≤ (2^40 * 26 : ℕ) := by exact_mod_cast hc
  push_cast at hq
  linarith

theorem sub_count_eq_starCount (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label) {Usable : Prop} (hu : Usable) (N : ℕ) :
    (Fintype.card {i : Fin N // Star p t x i.val} : ℚ) = starCount p t x Usable N := by
  unfold starCount ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : Star p t x i.val <;> simp [hu, hs]

theorem sub_count_eq_middleCount (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label) {V : Type} (md : MData V) (hid : History sz → V → Prop)
    {Usable : Prop} (hu : Usable) (N : ℕ) :
    (Fintype.card {i : Fin N // Mid p t x md hid i.val} : ℚ) =
      middleCount p t x md hid Usable N := by
  unfold middleCount ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hm : Mid p t x md hid i.val <;> simp [hu, hm]

theorem kc_usable_le {P S : Type} [Fintype P] [Fintype S] [DecidableEq S] (Pp inSign : P → Prop)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    {V : Type} (md : MData V) (hid : History sz → V → Prop) {Usable : Prop} (hu : Usable) (N : ℕ)
    (signOf : {q : P // Pp q ∧ inSign q} → S)
    (fib26 : ∀ s : S, (univ.filter (fun q => signOf q = s)).card ≤ 26)
    (padSlot : S × Fin 3115008 → {i : Fin N // Star p t x i.val})
    (padInj : Function.Injective padSlot)
    (midSlot : {q : P // Pp q ∧ ¬ inSign q} → {i : Fin N // Mid p t x md hid i.val})
    (midInj : Function.Injective midSlot) :
    119808 * kcOf Pp ≤ starCount p t x Usable N + 119808 * middleCount p t x md hid Usable N := by
  have hsplit : Fintype.card {q : P // Pp q} =
      Fintype.card {q : P // Pp q ∧ inSign q} + Fintype.card {q : P // Pp q ∧ ¬ inSign q} := by
    let eqv : {q : P // Pp q} ≃ {q : P // Pp q ∧ inSign q} ⊕ {q : P // Pp q ∧ ¬ inSign q} :=
      { toFun := fun ⟨q, hq⟩ => if hs : inSign q then .inl ⟨q, hq, hs⟩ else .inr ⟨q, hq, hs⟩
        invFun := fun | .inl ⟨q, hq, _⟩ => ⟨q, hq⟩ | .inr ⟨q, hq, _⟩ => ⟨q, hq⟩
        left_inv := fun ⟨q, hq⟩ => by by_cases hs : inSign q <;> simp [hs]
        right_inv := fun
          | .inl ⟨q, hq, hs⟩ => by simp [hs]
          | .inr ⟨q, hq, hs⟩ => by simp [hs] }
    rw [Fintype.card_congr eqv, Fintype.card_sum]
  have hs1 : Fintype.card {q : P // Pp q ∧ inSign q} ≤ 26 * Fintype.card S := by
    rw [← card_univ,
      card_eq_sum_card_fiberwise (f := signOf) (t := univ) (fun _ _ => mem_univ _)]
    calc (∑ s : S, (univ.filter (fun q => signOf q = s)).card)
        ≤ ∑ _s : S, 26 := sum_le_sum fun s _ => fib26 s
      _ = 26 * Fintype.card S := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hs2 : Fintype.card S * 3115008 ≤ Fintype.card {i : Fin N // Star p t x i.val} := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective padSlot padInj
  have hm1 : Fintype.card {q : P // Pp q ∧ ¬ inSign q} ≤
      Fintype.card {i : Fin N // Mid p t x md hid i.val} :=
    Fintype.card_le_of_injective midSlot midInj
  rw [kcOf_eq_card, ← sub_count_eq_starCount p t x hu N, ← sub_count_eq_middleCount p t x md hid hu N,
    hsplit]
  have q1 : (Fintype.card {q : P // Pp q ∧ inSign q} : ℚ) ≤ 26 * (Fintype.card S : ℚ) := by
    exact_mod_cast hs1
  have q2 : (Fintype.card S : ℚ) * 3115008 ≤ (Fintype.card {i : Fin N // Star p t x i.val} : ℚ) := by
    exact_mod_cast hs2
  have q3 : (Fintype.card {q : P // Pp q ∧ ¬ inSign q} : ℚ) ≤
      (Fintype.card {i : Fin N // Mid p t x md hid i.val} : ℚ) := by
    exact_mod_cast hm1
  push_cast
  linarith

/-- Discharges `hKb` of `residual_blocks` and `installedPath2752_gates` on every exterior `ω`. -/
theorem hKb_of_markers {Ω₀ P : Type} [Fintype P] {H : ℕ} (Us : Ω₀ → Prop)
    (Pp : Ω₀ → Fin H → Fin H → P → Prop) (star M : Ω₀ → Fin H → Fin H → ℚ)
    (s0 : ∀ ω a s, 0 ≤ star ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s)
    (hun : ∀ ω, ¬ Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ 3115008 * 2^40)
    (hus : ∀ ω, Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ star ω a s + 119808 * M ω a s) :
    ∀ ω, 119808 * (∑ a, ∑ s, kcOf (Pp ω a s)) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) + 3115008 * 2^40 * ((H : ℚ) * H) * ind (¬ Us ω) := by
  intro ω
  by_cases hu : Us ω
  · have hz : ind (¬ Us ω) = 0 := by unfold ind; rw [if_neg (not_not.mpr hu)]
    rw [hz, mul_zero, add_zero, mul_sum]
    calc (∑ a, 119808 * ∑ s, kcOf (Pp ω a s))
        = ∑ a, ∑ s, 119808 * kcOf (Pp ω a s) := sum_congr rfl fun a _ => mul_sum _ _ _
      _ ≤ ∑ a, ∑ s, (star ω a s + 119808 * M ω a s) :=
          sum_le_sum fun a _ => sum_le_sum fun s _ => hus ω hu a s
      _ = (∑ a, ∑ s, star ω a s) + 119808 * (∑ a, ∑ s, M ω a s) := by
          simp only [sum_add_distrib, ← mul_sum]
  · rw [ind_one hu, mul_one, mul_sum]
    have h1 : (∑ a : Fin H, 119808 * ∑ s : Fin H, kcOf (Pp ω a s)) ≤
        3115008 * 2^40 * ((H : ℚ) * H) := by
      calc (∑ a : Fin H, 119808 * ∑ s : Fin H, kcOf (Pp ω a s))
          = ∑ a : Fin H, ∑ s : Fin H, 119808 * kcOf (Pp ω a s) :=
            sum_congr rfl fun a _ => mul_sum _ _ _
        _ ≤ ∑ _a : Fin H, ∑ _s : Fin H, (3115008 * 2^40 : ℚ) :=
            sum_le_sum fun a _ => sum_le_sum fun s _ => hun ω hu a s
        _ = 3115008 * 2^40 * ((H : ℚ) * H) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hs : 0 ≤ ∑ a, ∑ s, star ω a s := sum_nonneg fun a _ => sum_nonneg fun s _ => s0 ω a s
    have hm : 0 ≤ ∑ a, ∑ s, M ω a s := sum_nonneg fun a _ => sum_nonneg fun s _ => m0 ω a s
    linarith

/-! ### Linked-exception bound `hLb` (PlayerResidual §5 & ReaderLinks §§3–5) -/

def h2_2752 : ℚ := 4 * readerM
def h3_2752 : ℚ := 5 * Short2755.Windows.floorQ + 6 * Short2755.Windows.floorQ^2

/-- Exact 256-bit cardinality bound for the 2-stage leaf test (119 low bits + limb 2 mod 131). -/
theorem card_target2_le (lo119 r131 : ℕ) :
    ((univ.filter (fun w : BitVec 256 =>
        w.toNat % 2^119 = lo119 ∧ ((w.toNat / 2^128) % 2^64) % 131 = r131)).card : ℚ) ≤
      h2_2752 * (2^256 : ℚ) := by
  let P119 : ℕ := 2^119
  let P128 : ℕ := 2^128
  let P64 : ℕ := 2^64
  let P192 : ℕ := 2^192
  let P9 : ℕ := 2^9
  change ((univ.filter (fun w : BitVec 256 =>
      w.toNat % P119 = lo119 ∧ ((w.toNat / P128) % P64) % 131 = r131)).card : ℚ) ≤ _
  by_cases hlo : lo119 < P119
  · let K131 : ℕ := (P64 + 130) / 131
    let S := univ.filter (fun w : BitVec 256 =>
      w.toNat % P119 = lo119 ∧ ((w.toNat / P128) % P64) % 131 = r131)
    let f : BitVec 256 → Fin P9 × Fin K131 × Fin P64 :=
      fun w =>
        (⟨(w.toNat / P119) % P9, Nat.mod_lt _ (by dsimp only [P9]; positivity)⟩,
         ⟨((w.toNat / P128) % P64) / 131,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.mod_lt _ (by dsimp only [P64]; positivity))
              (by dsimp only [K131, P64]; norm_num))⟩,
         ⟨w.toNat / P192,
            Nat.div_lt_of_lt_mul (by
              dsimp only [P192, P64]
              rw [show 2^192 * 2^64 = 2^256 by norm_num]
              exact w.isLt)⟩)
    have hc : S.card ≤ (univ : Finset (Fin P9 × Fin K131 × Fin P64)).card := by
      refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
      intro w₁ hw₁ w₂ hw₂ e
      have p₁ := (Finset.mem_filter.mp hw₁).2
      have p₂ := (Finset.mem_filter.mp hw₂).2
      have h₁a := p₁.1; have h₁b := p₁.2
      have h₂a := p₂.1; have h₂b := p₂.2
      have e1 : (w₁.toNat / P119) % P9 = (w₂.toNat / P119) % P9 :=
        congrArg (fun x => x.1.val) e
      have e2 : ((w₁.toNat / P128) % P64) / 131 = ((w₂.toNat / P128) % P64) / 131 :=
        congrArg (fun x => x.2.1.val) e
      have e3 : w₁.toNat / P192 = w₂.toNat / P192 :=
        congrArg (fun x => x.2.2.val) e
      have l1 : (w₁.toNat / P128) % P64 = (w₂.toNat / P128) % P64 := by
        rw [← Nat.div_add_mod ((w₁.toNat / P128) % P64) 131,
          ← Nat.div_add_mod ((w₂.toNat / P128) % P64) 131, e2, h₁b, h₂b]
      have u1 : w₁.toNat / P128 = w₂.toNat / P128 := by
        rw [← Nat.div_add_mod (w₁.toNat / P128) P64,
          ← Nat.div_add_mod (w₂.toNat / P128) P64,
          Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          show P128 * P64 = P192 by dsimp only [P128, P64, P192]; norm_num, e3, l1]
      have lo1 : w₁.toNat % P128 = w₂.toNat % P128 := by
        have hm (n : ℕ) : n % P128 = P119 * ((n / P119) % P9) + n % P119 := by
          have d1 : (n % P128) / P119 = (n / P119) % P9 := by
            rw [show P128 = P119 * P9 by dsimp only [P128, P119, P9]; norm_num,
              Nat.mod_mul_right_div_self]
          have d2 : (n % P128) % P119 = n % P119 :=
            Nat.mod_mod_of_dvd n ⟨P9, by dsimp only [P128, P119, P9]; norm_num⟩
          rw [← d1, ← d2, Nat.div_add_mod]
        rw [hm w₁.toNat, hm w₂.toNat, e1, h₁a, h₂a]
      apply BitVec.eq_of_toNat_eq
      rw [← Nat.div_add_mod w₁.toNat P128, ← Nat.div_add_mod w₂.toNat P128, u1, lo1]
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hc
    have hK : K131 = 140814840257324822 := by dsimp only [K131, P64]; norm_num
    rw [hK] at hc
    have hq : (S.card : ℚ) ≤ (P9 * (140814840257324822 * P64) : ℕ) := by exact_mod_cast hc
    change (S.card : ℚ) ≤ _
    refine hq.trans ?_
    dsimp only [P9, P64]
    unfold h2_2752 readerM
    norm_num
  · have hemp : univ.filter (fun w : BitVec 256 =>
        w.toNat % P119 = lo119 ∧ ((w.toNat / P128) % P64) % 131 = r131) = ∅ := by
      rw [filter_eq_empty_iff]
      intro w _ h
      exact hlo (h.1 ▸ Nat.mod_lt _ (by dsimp only [P119]; positivity))
    rw [hemp, card_empty, Nat.cast_zero]
    unfold h2_2752 readerM
    positivity

/-- Exact 256-bit cardinality bound for the 3-stage public-key residue test (`mod ⌊2^128 / 5⌋`). -/
theorem card_target3_le (r0 : ℕ) :
    ((univ.filter (fun w : BitVec 256 => w.toNat % (2^128 / 5) = r0)).card : ℚ) ≤
      h3_2752 * (2^256 : ℚ) := by
  let M0 : ℕ := 2^128 / 5
  by_cases hr : r0 < M0
  · let K0 : ℕ := 5 * 2^128 + 6
    let S := univ.filter (fun w : BitVec 256 => w.toNat % M0 = r0)
    let f : BitVec 256 → Fin K0 := fun w =>
      ⟨w.toNat / M0, Nat.div_lt_of_lt_mul (lt_of_lt_of_le w.isLt
        (by dsimp only [M0, K0]; norm_num))⟩
    have hc : S.card ≤ (univ : Finset (Fin K0)).card := by
      refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
      intro w₁ hw₁ w₂ hw₂ e
      have h₁ := (mem_filter.mp hw₁).2
      have h₂ := (mem_filter.mp hw₂).2
      have eq : w₁.toNat / M0 = w₂.toNat / M0 := congrArg Fin.val e
      apply BitVec.eq_of_toNat_eq
      rw [← Nat.div_add_mod w₁.toNat M0, ← Nat.div_add_mod w₂.toNat M0, eq, h₁, h₂]
    rw [card_univ, Fintype.card_fin] at hc
    have hq : (S.card : ℚ) ≤ (K0 : ℕ) := by exact_mod_cast hc
    change (S.card : ℚ) ≤ _
    refine hq.trans ?_
    dsimp only [K0]
    unfold h3_2752 Short2755.Windows.floorQ
    norm_num
  · have hemp : univ.filter (fun w : BitVec 256 => w.toNat % M0 = r0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro w _ h
      exact hr (h ▸ Nat.mod_lt _ (by dsimp only [M0]; positivity))
    rw [hemp, card_empty, Nat.cast_zero]
    unfold h3_2752 Short2755.Windows.floorQ
    positivity

/-- ReaderLinks (3) and (4): scalar bound `N f² + C(N,2) f² (h₂ + 3h₃) ≤ 6 N f²` for `N ≤ 2^127`. -/
theorem linked_scalar_bound {N : ℕ} (hN : N ≤ 2^127) :
    (N : ℚ) * Short2755.Windows.floorQ^2 +
      ((N * (N - 1) / 2 : ℕ) : ℚ) * Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) ≤
      6 * (N : ℚ) * Short2755.Windows.floorQ^2 := by
  have hrates : h2_2752 + 3 * h3_2752 ≤ 20 * Short2755.Windows.floorQ := by
    unfold h2_2752 h3_2752 readerM Short2755.Windows.floorQ
    norm_num
  have hcomb_nat : 2 * (N * (N - 1) / 2) ≤ N * N := by
    have h1 : N * (N - 1) / 2 * 2 ≤ N * (N - 1) := Nat.div_mul_le_self _ 2
    have h2 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
    omega
  have hcomb : ((N * (N - 1) / 2 : ℕ) : ℚ) ≤ (N : ℚ) * (N : ℚ) / 2 := by
    have hq : (2 : ℚ) * ((N * (N - 1) / 2 : ℕ) : ℚ) ≤ (N : ℚ) * (N : ℚ) := by
      exact_mod_cast hcomb_nat
    linarith
  have hNf : (N : ℚ) * Short2755.Windows.floorQ ≤ 1 / 2 := by
    have hNq : (N : ℚ) ≤ (2^127 : ℕ) := by exact_mod_cast hN
    unfold Short2755.Windows.floorQ
    push_cast at hNq
    linarith
  have hf2 : 0 ≤ Short2755.Windows.floorQ^2 := sq_nonneg _
  have hpos : 0 ≤ h2_2752 + 3 * h3_2752 := by
    unfold h2_2752 h3_2752 readerM Short2755.Windows.floorQ; positivity
  have step1 : ((N * (N - 1) / 2 : ℕ) : ℚ) * Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) ≤
      ((N : ℚ) * (N : ℚ) / 2) * Short2755.Windows.floorQ^2 * (20 * Short2755.Windows.floorQ) := by
    have a := mul_le_mul_of_nonneg_right hcomb hf2
    exact mul_le_mul a hrates hpos (by positivity)
  have step2 : ((N : ℚ) * (N : ℚ) / 2) * Short2755.Windows.floorQ^2 *
      (20 * Short2755.Windows.floorQ) =
      10 * ((N : ℚ) * Short2755.Windows.floorQ) * ((N : ℚ) * Short2755.Windows.floorQ^2) := by ring
  have step3 : 10 * ((N : ℚ) * Short2755.Windows.floorQ) * ((N : ℚ) * Short2755.Windows.floorQ^2) ≤
      5 * (N : ℚ) * Short2755.Windows.floorQ^2 := by
    have hNnn : 0 ≤ (N : ℚ) * Short2755.Windows.floorQ^2 := mul_nonneg (Nat.cast_nonneg N) hf2
    have hm := mul_le_mul_of_nonneg_right hNf hNnn
    linarith
  linarith

/-- One-coordinate conditional integration on `Fin N → A` via `Equiv.piSplitAt`. -/
theorem sum_ind_splitAt {A : Type} [Fintype A] [Nonempty A] {N : ℕ} (i : Fin N)
    (Pre : (Fin N → A) → Prop) (Tgt : (Fin N → A) → A → Prop) (rate : ℚ)
    (hPre : ∀ d₁ d₂ : Fin N → A, (∀ j ≠ i, d₁ j = d₂ j) → (Pre d₁ ↔ Pre d₂))
    (hTgt : ∀ d₁ d₂ : Fin N → A, (∀ j ≠ i, d₁ j = d₂ j) → Tgt d₁ = Tgt d₂)
    (hCard : ∀ d, Pre d → ((univ.filter (Tgt d)).card : ℚ) ≤ rate * (Fintype.card A : ℚ)) :
    (∑ d : Fin N → A, ind (Pre d ∧ Tgt d (d i))) ≤
      rate * ∑ d : Fin N → A, ind (Pre d) := by
  let e := Equiv.piSplitAt i (fun _ : Fin N => A)
  let a0 : A := Classical.choice ‹Nonempty A›
  have agr : ∀ (a : A) (r : {j : Fin N // j ≠ i} → A) (j : Fin N), j ≠ i →
      e.symm (a, r) j = e.symm (a0, r) j := by
    intro a r j hj
    change (if h : j = i then _ else r ⟨j, h⟩) = (if h : j = i then _ else r ⟨j, h⟩)
    rw [dif_neg hj, dif_neg hj]
  have lhs : (∑ d : Fin N → A, ind (Pre d ∧ Tgt d (d i))) =
      ∑ r : {j : Fin N // j ≠ i} → A,
        ind (Pre (e.symm (a0, r))) * ((univ.filter (Tgt (e.symm (a0, r)))).card : ℚ) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    by_cases hp : Pre (e.symm (a0, r))
    · rw [ind_one hp, one_mul]
      have hsum : (∑ a : A, ind (Pre (e.symm (a, r)) ∧ Tgt (e.symm (a, r)) (e.symm (a, r) i))) =
          ∑ a : A, ind (Tgt (e.symm (a0, r)) a) := by
        refine sum_congr rfl fun a _ => ?_
        have hp' : Pre (e.symm (a, r)) := (hPre _ _ (agr a r)).mpr hp
        have ht' : Tgt (e.symm (a, r)) = Tgt (e.symm (a0, r)) := hTgt _ _ (agr a r)
        have hi' : e.symm (a, r) i = a := by
          change (if h : i = i then _ else _) = a
          rw [dif_pos rfl]
        rw [ht', hi']
        unfold ind
        by_cases hta : Tgt (e.symm (a0, r)) a <;> simp [hp', hta]
      rw [hsum, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun a _ => ?_
      unfold ind; split <;> simp
    · have h0 : ind (Pre (e.symm (a0, r))) = 0 := by unfold ind; rw [if_neg hp]
      rw [h0, zero_mul]
      refine sum_eq_zero fun a _ => ?_
      have hp' : ¬ Pre (e.symm (a, r)) := fun h => hp ((hPre _ _ (agr a r)).mp h)
      unfold ind
      rw [if_neg (fun h => hp' h.1)]
  have rhs : (∑ d : Fin N → A, ind (Pre d)) =
      (Fintype.card A : ℚ) * ∑ r : {j : Fin N // j ≠ i} → A, ind (Pre (e.symm (a0, r))) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have hcongr : (∑ a : A, ind (Pre (e.symm (a, r)))) =
        ∑ _a : A, ind (Pre (e.symm (a0, r))) := by
      refine sum_congr rfl fun a _ => ?_
      have hiff := hPre _ _ (agr a r)
      unfold ind
      by_cases hp : Pre (e.symm (a0, r))
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
    rw [hcongr, sum_const, card_univ, nsmul_eq_mul]
  rw [lhs, rhs, ← mul_assoc, mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases hp : Pre (e.symm (a0, r))
  · rw [ind_one hp, one_mul, mul_one]
    exact hCard _ hp
  · have h0 : ind (Pre (e.symm (a0, r))) = 0 := by unfold ind; rw [if_neg hp]
    rw [h0, zero_mul, mul_zero]

theorem sum_range_double (m : ℕ) : 2 * (∑ i ∈ range m, i) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    rcases m with _ | m
    · rfl
    · change (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1)
      ring

theorem card_lt_pairs (N : ℕ) :
    (univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N * (N - 1) / 2 := by
  have e1 : (univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = ∑ j : Fin N, j.val := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h1 : (∑ i : Fin N, if i < j then 1 else 0) = (univ.filter (fun i : Fin N => i < j)).card := by
      rw [card_filter]
    rw [h1]
    have hbij : (univ.filter (fun i : Fin N => i < j)).card = (range j.val).card := by
      refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        (fun a _ b _ h => Fin.ext h) ?_
      intro k hk
      have hkj : k < j.val := mem_range.mp hk
      exact ⟨⟨k, hkj.trans j.isLt⟩, mem_filter.mpr ⟨mem_univ _, hkj⟩, rfl⟩
    rw [hbij, card_range]
  rw [e1, Fin.sum_univ_eq_sum_range (fun i => i)]
  have h2 := sum_range_double N
  omega

/-- Full tape-filtration bound for `linkedL` over `d : Tp N` (PlayerResidual §5, ReaderLinks §§4–5). -/
theorem tape_linked_sum {N : ℕ} (hN : N ≤ 2^127) (L : Tp N → Prop)
    (Nonterm : Fin N → Tp N → Prop)
    (PairEv : Fin N → Fin N → Tp N → Prop)
    (hcov : ∀ d, L d → (∃ i, Nonterm i d) ∨ ∃ v u : Fin N, v < u ∧ PairEv v u d)
    (hnt : ∀ i : Fin N, (∑ d : Tp N, ind (Nonterm i d)) ≤
      Short2755.Windows.floorQ^2 * (Fintype.card (Tp N) : ℚ))
    (hpair : ∀ v u : Fin N, v < u → (∑ d : Tp N, ind (PairEv v u d)) ≤
      Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ)) :
    (∑ d : Tp N, ind (L d)) ≤
      (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) := by
  have pw : ∀ d : Tp N, ind (L d) ≤
      (∑ i : Fin N, ind (Nonterm i d)) +
        ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ind (PairEv p.1 p.2 d) := by
    intro d
    have a0 : 0 ≤ ∑ i : Fin N, ind (Nonterm i d) := sum_nonneg fun _ _ => ind_nn _
    have b0 : 0 ≤ ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ind (PairEv p.1 p.2 d) :=
      sum_nonneg fun _ _ => ind_nn _
    by_cases hl : L d
    · rw [ind_one hl]
      rcases hcov d hl with ⟨i, hi⟩ | ⟨v, u, hvu, hp⟩
      · have h1 : (1 : ℚ) ≤ ∑ j : Fin N, ind (Nonterm j d) := by
          rw [← ind_one hi]
          exact single_le_sum (fun _ _ => ind_nn _) (mem_univ i)
        linarith
      · have h1 : (1 : ℚ) ≤
            ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ind (PairEv p.1 p.2 d) := by
          rw [← ind_one hp]
          exact single_le_sum (fun _ _ => ind_nn _) (mem_filter.mpr ⟨mem_univ (v, u), hvu⟩)
        linarith
    · unfold ind at *; rw [if_neg hl]; linarith
  calc (∑ d : Tp N, ind (L d))
      ≤ ∑ d : Tp N, ((∑ i : Fin N, ind (Nonterm i d)) +
          ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ind (PairEv p.1 p.2 d)) :=
        sum_le_sum fun d _ => pw d
    _ = (∑ i : Fin N, ∑ d : Tp N, ind (Nonterm i d)) +
          ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ∑ d : Tp N, ind (PairEv p.1 p.2 d) := by
        rw [sum_add_distrib]
        exact congrArg₂ (· + ·) sum_comm sum_comm
    _ ≤ (∑ _i : Fin N, Short2755.Windows.floorQ^2 * (Fintype.card (Tp N) : ℚ)) +
          ∑ _p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
            Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ) := by
        refine add_le_add (sum_le_sum fun i _ => hnt i) (sum_le_sum fun p hp => ?_)
        exact hpair p.1 p.2 (mem_filter.mp hp).2
    _ = (Fintype.card (Tp N) : ℚ) * ((N : ℚ) * Short2755.Windows.floorQ^2 +
          ((N * (N - 1) / 2 : ℕ) : ℚ) * Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_lt_pairs, nsmul_eq_mul]
        ring
    _ ≤ (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) :=
        mul_le_mul_of_nonneg_left (linked_scalar_bound hN) (Nat.cast_nonneg _)

/-- Population-level `hL` over `Ω₀ × Fin H × Fin H` from a preparation-by-tape decomposition. -/
theorem hL_of_tapes {Ω₀ E₀ : Type} [Fintype Ω₀] [Fintype E₀] {H N : ℕ}
    (equiv : E₀ × Tp N ≃ Ω₀) (L : Ω₀ → Fin H → Fin H → Prop)
    (hE : ∀ (e : E₀) (a s : Fin H),
      (∑ d : Tp N, ind (L (equiv (e, d)) a s)) ≤
        (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) := by
  have hcard : (Fintype.card Ω₀ : ℚ) = (Fintype.card E₀ : ℚ) * (Fintype.card (Tp N) : ℚ) := by
    have c := Fintype.card_congr equiv.symm
    rw [Fintype.card_prod] at c
    exact_mod_cast c
  rw [← equiv.sum_comp, Fintype.sum_prod_type]
  calc (∑ e : E₀, ∑ d : Tp N, ∑ a : Fin H, ∑ s : Fin H, ind (L (equiv (e, d)) a s))
      = ∑ e : E₀, ∑ a : Fin H, ∑ s : Fin H, ∑ d : Tp N, ind (L (equiv (e, d)) a s) := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ _e : E₀, ∑ _a : Fin H, ∑ _s : Fin H,
          (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) :=
        sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun s _ => hE e a s
    _ = ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
        ring

/-! ### Inactive-issue launch bound `hIb` via `V_p`-deletion fibers (PlayerResidual §4, NonceRisk §1) -/

set_option exponentiation.threshold 1600 in
theorem hI_of_vp_fibers {Z P : Type} [Fintype Z] [Fintype P]
    (I : Z → Prop) (Bad : Z → Prop) (Pp Ip : Z → P → Prop)
    (Base Vp : P → Type) [∀ p, Fintype (Base p)] [∀ p, Fintype (Vp p)]
    (splitP : ∀ p, Base p × Vp p ≃ Z)
    (BaseGood : ∀ p, Base p → Prop)
    (hBad : (∑ z : Z, ind (Bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500)
    (hCov : ∀ z, I z → Bad z ∨ ∃ p, BaseGood p ((splitP p).symm z).1 ∧ Ip z p)
    (hPp : ∀ p (b : Base p) (v : Vp p), BaseGood p b → Pp (splitP p (b, v)) p)
    (hRep : ∀ p (b : Base p), BaseGood p b →
      (∑ v : Vp p, ind (Ip (splitP p (b, v)) p)) ≤
        119808 * Short2755.Windows.floorQ * (Fintype.card (Vp p) : ℚ)) :
    (∑ z : Z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ z : Z, kcOf (Pp z) := by
  have pw : ∀ z : Z, ind (I z) ≤
      ind (Bad z) + ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) := by
    intro z
    have b0 := ind_nn (Bad z)
    have s0 : 0 ≤ ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) :=
      sum_nonneg fun _ _ => ind_nn _
    by_cases hi : I z
    · rw [ind_one hi]
      rcases hCov z hi with hb | ⟨p, hg, hip⟩
      · rw [ind_one hb]; linarith
      · have hgi : BaseGood p ((splitP p).symm z).1 ∧ Ip z p := ⟨hg, hip⟩
        have h1 : (1 : ℚ) ≤ ∑ q : P, ind (BaseGood q ((splitP q).symm z).1 ∧ Ip z q) := by
          rw [← ind_one hgi]
          exact single_le_sum (fun _ _ => ind_nn _) (mem_univ p)
        linarith
    · unfold ind at *; rw [if_neg hi]; linarith
  have perP : ∀ p : P,
      (∑ z : Z, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p)) ≤
        119808 * Short2755.Windows.floorQ * ∑ z : Z, ind (Pp z p) := by
    intro p
    rw [← (splitP p).sum_comp, ← (splitP p).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun b _ => ?_
    simp only [Equiv.symm_apply_apply]
    by_cases hg : BaseGood p b
    · have h1 : (∑ v : Vp p, ind (BaseGood p b ∧ Ip (splitP p (b, v)) p)) =
          ∑ v : Vp p, ind (Ip (splitP p (b, v)) p) := by
        refine sum_congr rfl fun v _ => ?_
        unfold ind
        by_cases hip : Ip (splitP p (b, v)) p <;> simp [hg, hip]
      have h2 : (∑ v : Vp p, ind (Pp (splitP p (b, v)) p)) = (Fintype.card (Vp p) : ℚ) := by
        calc (∑ v : Vp p, ind (Pp (splitP p (b, v)) p))
            = ∑ _v : Vp p, (1 : ℚ) := sum_congr rfl fun v _ => ind_one (hPp p b v hg)
          _ = (Fintype.card (Vp p) : ℚ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [h1, h2]
      exact hRep p b hg
    · have h0 : (∑ v : Vp p, ind (BaseGood p b ∧ Ip (splitP p (b, v)) p)) = 0 := by
        refine sum_eq_zero fun v _ => ?_
        unfold ind; rw [if_neg (fun h => hg h.1)]
      rw [h0]
      exact mul_nonneg (by unfold Short2755.Windows.floorQ; positivity)
        (sum_nonneg fun _ _ => ind_nn _)
  calc (∑ z : Z, ind (I z))
      ≤ ∑ z : Z, (ind (Bad z) + ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p)) :=
        sum_le_sum fun z _ => pw z
    _ = (∑ z : Z, ind (Bad z)) +
          ∑ p : P, ∑ z : Z, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ (Fintype.card Z : ℚ) / 2^1500 +
          ∑ p : P, 119808 * Short2755.Windows.floorQ * ∑ z : Z, ind (Pp z p) :=
        add_le_add hBad (sum_le_sum fun p _ => perP p)
    _ = (Fintype.card Z : ℚ) / 2^1500 +
          119808 * Short2755.Windows.floorQ * ∑ z : Z, kcOf (Pp z) := by
        rw [← mul_sum, sum_comm]
        rfl

/-! ### Population-summed residual and grid path theorems (`ReaderGuards2752.md` §4) -/

set_option exponentiation.threshold 1600 in
theorem residual_pop {Ω₀ : Type} [Fintype Ω₀] (H : ℕ) (Us : Ω₀ → Prop)
    (I L : Ω₀ → Fin H → Fin H → Prop) (Kc star mid : Ω₀ → Fin H → Fin H → ℚ) (ε : ℚ) (N : ℕ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, mid ω a s) + 3115008 * 2^40 * (H * H : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, ind (residualR (I ω a s) (L ω a s))) ≤
      Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, star ω a s) +
        119808 * Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, mid ω a s) +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have r := residual_sum (Z := Ω₀ × Fin H × Fin H) (fun z => I z.1 z.2.1 z.2.2)
    (fun z => L z.1 z.2.1 z.2.2) (fun z => Kc z.1 z.2.1 z.2.2) (fun z => star z.1 z.2.1 z.2.2)
    (fun z => mid z.1 z.2.1 z.2.2) ε N
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at r
  push_cast at r
  apply r
  · linarith
  · have s := sum_le_sum fun ω (_ : ω ∈ univ) => hKb ω
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_ind_not, hε] at s
    have e : (3115008 * 2^40 * ((H : ℚ) * H)) * (ε * Fintype.card Ω₀) =
        3115008 * 2^40 * ε * ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) := by ring
    linarith
  · linarith

set_option exponentiation.threshold 1600 in
/-- `installedPath2752_gates` consuming population-summed `hI_pop` and `hL_pop` + per-`ω` `hKb`,
outputting the identical `GridBounds.path` bound. -/
theorem installedPath2752_gates_pop {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) (xω ω)
          (Run (gridService Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) N (gridIE Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridService Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  have A1 : (∑ ω, ∑ a, ∑ s, X ω a s) ≤ (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) +
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) := by
    have := usable_split Us (2^128) X x1
    rwa [c128] at this
  have A2 : (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) ≤
      ∑ ω : {ω // Us ω}, ∑ a, ∑ s, ind (Keep ω.1 a s) :=
    sum_le_sum fun ω _ => sum_le_sum fun a _ => sum_le_sum fun s _ => hX ω a s
  have split : ∀ (ω : {ω // Us ω}) a s, SignSplitKG pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (I ω.1 a s) False N := fun ω a s =>
    signSplitKG_mono _ _ _ _ _ _ _ _ _ N (hIL ω a s)
      (signSplitKG_launch pg (key a s) _ _ (tω ω) (xω ω) N _ _ (Active ω a s) (Fits ω a s)
        (lastWriter ω a s) (fits ω a s))
  have descent : ∀ (ω : {ω // Us ω}) a s, DescentK pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P [] y N := fun ω a s =>
    descentK_reader pg (key a s) _ _ (tω ω) (xω ω) N _ _ _ _ _ P (xsA ω a s) (yA ω a s) y
      (so ω a s) (signal ω a s)
  have cnt : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, gridIE Δω dω tω xω G ω a s i) ≤ D0 ω.1 a s + M ω.1 a s + A ω.1 a s := by
    intro ω a s
    have c := cnt_four (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U (G ω a s).R (G ω a s).Q
      (G ω a s).zavail (G ω a s).M (G ω a s).hid (G ω a s).vs (G ω a s).fi (G ω a s).vo
      (G ω a s).un (G ω a s).pl N
    have := hD0 ω a s; have := hM ω a s; have := hA ω a s
    unfold gridIE; linarith
  have A3 := reader_pay N pg (gridDest Δω dω tω xω G) (gridService Δω dω) tω xω
    (fun ω => Keep ω.1) (gridIE Δω dω tω xω G) (fun ω => I ω.1) (fun ω => L ω.1) (fun ω => η ω.1)
    P y (fun ω => D0 ω.1) (fun ω => M ω.1) (fun ω => A ω.1)
    (coupled_grid Δω dω tω xω G pg hΔ hk) split descent cnt
  rw [c128] at A3
  have B1 := sum3_sub_le Us (fun ω a s => ind (residualR (I ω a s) (L ω a s))) (fun _ _ _ => ind_nn _)
  have B2 := sum3_sub_le Us (fun ω a s => D0 ω a s + M ω a s + A ω a s)
    (fun ω a s => by have := d0 ω a s; have := m0 ω a s; have := a0 ω a s; linarith)
  have B3 := sum3_sub_le Us (fun ω a s => ind (η ω a s)) (fun _ _ _ => ind_nn _)
  have B4 : (∑ ω : {ω // Us ω}, (J (states (xω ω) (gridService Δω dω ω) (tω ω) N) : ℚ)) ≤
      ∑ ω, Jx ω := (sum_le_sum fun ω _ => hJ ω).trans (sum_sub_le Us Jx j0)
  have C1 := residual_pop (2^128) Us I L Kc star M ε N hε (by rwa [c128]) hKb (by rwa [c128])
  rw [c128] at C1
  have F1 := sum_le_sum fun ω (_ : ω ∈ univ) =>
    sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun s (_ : s ∈ univ) => budget ω a s
  simp only [sum_add_distrib] at F1
  have Fj : (∑ ω, ∑ a : Fin (2^128), ∑ s : Fin (2^128), Short2755.Windows.floorQ * Jx ω) =
      2^128 * ∑ ω, Jx ω := by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => sum_floor_const (Jx ω)
  have Fz : (∑ ω, ∑ a, ∑ s, readerGamma' * Z ω a s) = readerGamma' * ∑ ω, ∑ a, ∑ s, Z ω a s := by
    simp only [mul_sum]
  have Fs : (∑ ω, ∑ a, ∑ s, Short2755.Windows.floorQ * star ω a s) =
      Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, star ω a s := by
    simp only [mul_sum]
  rw [Fj, Fz, Fs] at F1
  have G1 : (∑ ω, ∑ a, ∑ s, (D0 ω a s + M ω a s + A ω a s)) =
      (∑ ω, ∑ a, ∑ s, D0 ω a s) + (∑ ω, ∑ a, ∑ s, M ω a s) + ∑ ω, ∑ a, ∑ s, A ω a s := by
    simp only [sum_add_distrib]
  have G2 : (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) =
      (∑ ω, ∑ a, ∑ s, T ω a s) + ∑ ω, ∑ a, ∑ s, ind (η ω a s) := by
    simp only [sum_add_distrib]
  obtain ⟨g0, gab⟩ := gamma_absorb
  have zs : 0 ≤ ∑ ω, ∑ a, ∑ s, Z ω a s :=
    sum_nonneg fun ω _ => sum_nonneg fun a _ => sum_nonneg fun s _ => z0 ω a s
  have cf : 0 ≤ 1 + 119808 * Short2755.Windows.floorQ := by
    unfold Short2755.Windows.floorQ; norm_num
  have H1 := mul_le_mul_of_nonneg_left eM cf
  have H2 := mul_le_mul_of_nonneg_right gab zs
  have e1 : (1 + 119808 * Short2755.Windows.floorQ) * (readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s) =
      (1 + 119808 * Short2755.Windows.floorQ) * readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by ring
  rw [G2]
  have j2 := mul_le_mul_of_nonneg_left B4 (by norm_num : (0 : ℚ) ≤ 2^128)
  linarith [A1, A2, A3, B1, B2, B3, C1, F1, G1, eD, eA, H1, H2, e1, j2]

#print axioms ind_hitMid_le_middleCount
#print axioms kc_unusable_le
#print axioms kc_usable_le
#print axioms hKb_of_markers
#print axioms card_target2_le
#print axioms card_target3_le
#print axioms linked_scalar_bound
#print axioms sum_ind_splitAt
#print axioms tape_linked_sum
#print axioms hL_of_tapes
#print axioms hI_of_vp_fibers
#print axioms residual_pop
#print axioms installedPath2752_gates_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Carbon2ReaderResidualSync
