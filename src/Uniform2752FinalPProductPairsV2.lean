import Uniform2752FinalPProductQuietPinV2
import Uniform2752FinalPProductEventsV2
import Uniform2752FinalPPinned4Transfer
import Uniform2752FinalPModelTermV2
import Uniform2752GuardFeeFlat
import Uniform2752QuietKindPred
import Uniform2752QuietHistoryRow

/-!
Statement and proofs; built by the lead before landing.

Statement first. Terminal `(history, quiet)` witness construction, late-pair prefix domination,
block-3 multiple-group counting, dyadic `χ(τ)` quota splitting, quiet-discount accounting, and
terminal `CstPhysV2` comparison for complete 11-block plain-run records (sections 2–4 of the
Product late-pair analysis):
* `analyticQuotaU`, `checkQuotaRow`, `checkQuotaTable`, and `quotaList_sum_eq_analyticQuota`:
  computable dyadic quota weights at shifts `0..3` and exact equality against cell `quota` tables;
* `recSet`, `recOrdStatus`, `recStatus`, `recSlotPrice`, `recTotalPrice`, `recordWitness`, and
  `recordWitness_valid`:
  single admissible `(history, quiet)` terminal `WitnessV2 k q 11` for each nonempty 11-block
  plain-run record `R`, independent of guard tests, columns, rank words, and pairs;
* `pairs_record_bound`: equation (2) bounding `E[1_R 1_{paired prefixes agree} F(sites)]` by
  `W · d^c · η^b · L_R(F)` for every `FlatFn` test `F` and `b` disjoint pairs with late second
  coordinates;
* `seenAtThree`, `earlyPlusRoot_le_seenAtThree`, `sortedMatchings`, and `record_tail_bound`:
  `k₀ + e_early ≤ s₃`, `τ ≤ min(⌊q/2⌋, F + D)`, and the `(q - 2)_{2b} η^b / (2^b b!)` matching
  union bound `T_b`;
* `record_quota_fee_le`, `quiet_discount_le_activations`, and `witness_guard_le_cstPhysV2`:
  equation (3) with dyadic `χ` splitting into `analyticQuotaU`, `d^c ≤ d^(q - k₀) ∏ ρ^(m_b)`,
  and terminal `2^40 L_R(Moment.fee (laneTheta q s.k r) ·) ≤ CstPhysV2 k q Oe 11 s r`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29

/-! ### Computable Quota Weights, Table Checker, and Pair Matchings (No Classical Choice) -/

/-- Matching tail bound `T_b = min(1, (q - 2)_{2b} η^b / (2^b b!))` (`T_0 = 1`, `T_4 = 0`). -/
def pairTailBound (u q b : ℕ) : ℚ :=
  if b = 0 then 1
  else if 4 ≤ b then 0
  else
    let eta : ℚ := (40 : ℚ) / (39 * 16 * ((u - 1 : ℕ) : ℚ))
    min 1
      (((Nat.descFactorial (q - 2) (2 * b) : ℚ) * eta ^ b) /
        ((2 : ℚ) ^ b * (Nat.factorial b : ℚ)))

/-- Threshold index `m_i = min(⌊q/2⌋, max(1, ⌊s/2⌋) + i)` (`i = 0, 1, 2`), `m_3 = ⌊q/2⌋`. -/
def tauIdx (q s i : ℕ) : ℕ :=
  if i = 3 then q / 2 else min (q / 2) (max 1 (s / 2) + i)

/-- Computable form of `Reentry.chiQuota q τ = 16 q / (q + 30 τ)`. -/
def chiQuotaRat (q τ : ℕ) : ℚ :=
  (16 * (q : ℚ)) / ((q : ℚ) + 30 * (τ : ℚ))

/-- Base dyadic exponent `j ∈ {0, 1, 2}` for `χ ∈ [1, 8]` (`2^j ≤ χ ≤ 2^(j+1)`). -/
def chiShift (χ : ℚ) : ℕ :=
  if (4 : ℚ) ≤ χ then 2 else if (2 : ℚ) ≤ χ then 1 else 0

/-- Contribution of step `i ∈ {0, 1, 2, 3}` to shift `v : Fin 4` in `analyticQuotaU`. -/
def quotaStepWt (u q s i : ℕ) (v : Fin 4) : ℚ :=
  let dT := pairTailBound u q i - pairTailBound u q (i + 1)
  let χ := chiQuotaRat q (tauIdx q s i)
  let j := chiShift χ
  let wLo := (2 : ℚ) - χ / (2 : ℚ) ^ j
  let wHi := χ / (2 : ℚ) ^ j - 1
  (if v.val = j then dT * wLo else 0) + (if v.val = j + 1 then dT * wHi else 0)

/-- Analytic 4-shift quota probability vector `Q_v(u, q, s)` (`v : Fin 4`). -/
def analyticQuotaU (u q s : ℕ) (v : Fin 4) : ℚ :=
  quotaStepWt u q s 0 v + quotaStepWt u q s 1 v +
    quotaStepWt u q s 2 v + quotaStepWt u q s 3 v

/-- Computable equality check of one `quota s` list against `analyticQuotaU u q s`. -/
def checkQuotaRow (u q s : ℕ) (row : List (ℕ × ℕ × ℕ)) : Bool :=
  row.all (fun mx => decide (mx.1 < 4 ∧ mx.2.2 ≠ 0)) &&
    (decide (((row.filter fun mx => mx.1 == 0).map
        fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum = analyticQuotaU u q s ⟨0, by decide⟩) &&
     decide (((row.filter fun mx => mx.1 == 1).map
        fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum = analyticQuotaU u q s ⟨1, by decide⟩) &&
     decide (((row.filter fun mx => mx.1 == 2).map
        fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum = analyticQuotaU u q s ⟨2, by decide⟩) &&
     decide (((row.filter fun mx => mx.1 == 3).map
        fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum = analyticQuotaU u q s ⟨3, by decide⟩))

/-- Computable equality check of `quota` across all `0 ≤ s ≤ q`. -/
def checkQuotaTable (u q : ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (q + 1)).all fun s => checkQuotaRow u q s (quota s)

/-- All unordered `b`-matchings of a nodup list `L`, represented canonically with `(L_i, L_j)` (`i < j`). -/
def sortedMatchings {α : Type} [DecidableEq α] : ℕ → List α → List (List (α × α))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | b + 1, x :: xs =>
      sortedMatchings (b + 1) xs ++
        xs.flatMap fun y =>
          (sortedMatchings b (xs.erase y)).map fun ps => (x, y) :: ps

open scoped Classical BigOperators NNRat
noncomputable section

private theorem mem_filter_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} {x : α} :
    x ∈ @Finset.filter α P instDec s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P instDec s x

private theorem filter_subset_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    (s : Finset α) :
    @Finset.filter α P instDec s ⊆ s :=
  @Finset.filter_subset α P instDec s

private theorem filter_congr_iff {α : Type} {P Q : α → Prop}
    {instP : DecidablePred P} {instQ : DecidablePred Q} {s : Finset α}
    (h : ∀ x ∈ s, P x ↔ Q x) :
    @Finset.filter α P instP s = @Finset.filter α Q instQ s :=
  @Finset.filter_congr α P Q instP instQ s h

private theorem card_filter_eq_sum_ite {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    (@Finset.filter α P instDec s).card = ∑ x ∈ s, @ite _ (P x) (instDec x) 1 0 :=
  @Finset.card_filter α P instDec s

private theorem sum_filter_eq_sum_ite {α β : Type} [AddCommMonoid β]
    {P : α → Prop} {instDec : DecidablePred P} {s : Finset α} {f : α → β} :
    (∑ x ∈ @Finset.filter α P instDec s, f x) =
      ∑ x ∈ s, @ite _ (P x) (instDec x) (f x) 0 :=
  @Finset.sum_filter α β s _ P instDec f

/-! ### Section 1: 11-Block Plain-Run Records and Single-Slot Representative Domination -/

/-- Helper core subset for slot `h` after `b ≤ 11` blocks of plain-run record `R`. -/
def recSet (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    ℕ → Fin q → Finset (Reentry.Core k)
  | 0, h =>
      Reentry.rootSet (Reentry.routeOf k) (Contacts.fromRoute (Reentry.coreWord k z)) K h
  | b + 1, h =>
      if hb : b < 11 then
        (recSet k z K R b h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x)
            (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b) (R ⟨b, hb⟩ h)
      else recSet k z K R b h

theorem recSet_subset_prev (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (b : ℕ) (h : Fin q) :
    recSet k z K R (b + 1) h ⊆ recSet k z K R b h := by
  rw [recSet.eq_2]
  by_cases hb : b < 11
  · rw [dif_pos hb]; exact filter_subset_iff _
  · rw [dif_neg hb]

theorem recSet_subset_le (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    (h : Fin q) :
    recSet k z K R b₂ h ⊆ recSet k z K R b₁ h := by
  induction b₂, hle using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ b _ ih => exact (recSet_subset_prev k z K R b h).trans ih

theorem mem_recSet_eleven_iff (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (x : Reentry.Core k) :
    x ∈ recSet k z K R 11 h ↔
      x ∈ Reentry.rootSet (Reentry.routeOf k) (Contacts.fromRoute (Reentry.coreWord k z)) K h ∧
        ∀ b : Fin 11,
          Reentry.Models (Reentry.routeOf k x)
            (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b.val) (R b h) := by
  have haux : ∀ n ≤ 11,
      x ∈ recSet k z K R n h ↔
        x ∈ Reentry.rootSet (Reentry.routeOf k) (Contacts.fromRoute (Reentry.coreWord k z)) K h ∧
          ∀ b : Fin 11, b.val < n →
            Reentry.Models (Reentry.routeOf k x)
              (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b.val) (R b h) := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [recSet]
    | succ n ih =>
        intro hn
        have hn11 : n < 11 := by omega
        unfold recSet
        rw [dif_pos hn11, mem_filter_iff, ih hn11.le]
        constructor
        · rintro ⟨⟨h0, hall⟩, hcur⟩
          refine ⟨h0, fun b hb => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
          · exact hall b hlt
          · have hbeq : b = ⟨n, hn11⟩ := Fin.ext heq
            rw [hbeq]
            exact hcur
        · rintro ⟨h0, hall⟩
          exact ⟨⟨h0, fun b hb => hall b (Nat.lt_succ_of_lt hb)⟩,
            hall ⟨n, hn11⟩ (Nat.lt_succ_self n)⟩
  rw [haux 11 le_rfl]
  exact and_congr_right fun _ => ⟨fun hall b => hall b b.isLt, fun hall b _ => hall b⟩

private theorem recRootSet_piFinset_eq_coreSetFiber (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) :
    Fintype.piFinset
      (Reentry.rootSet (Reentry.routeOf k) (Contacts.fromRoute (Reentry.coreWord k z)) K) =
      coreSetFiber k q z.1 K := by
  have hA := Reentry.canonical k
  have hz0 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  ext a
  simp only [Fintype.mem_piFinset, Reentry.rootSet, coreSetFiber, mem_filter_iff,
    Finset.mem_univ, true_and]
  constructor
  · intro hall
    ext h
    simp only [mem_filter_iff, Finset.mem_univ, true_and]
    rw [← hall h, Fin.ext_iff, Fin.ext_iff, hA.1 (a h), hz0]
  · intro hK h
    rw [← hK]
    simp only [mem_filter_iff, Finset.mem_univ, true_and]
    rw [Fin.ext_iff, hA.1 (a h), hz0, Fin.ext_iff]

/-- Lift `OrdStatus b` into `OrdStatus (b + 1)` with unchanged `toStatus`. -/
def ordStatusLift {b : ℕ} : OrdStatus b → OrdStatus (b + 1)
  | none => none
  | some (Sum.inl ()) => some (Sum.inl ())
  | some (Sum.inr (a, i, r2)) =>
      some (Sum.inr (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, i, r2))

theorem ordStatusLift_toStatus {b : ℕ} (o : OrdStatus b) :
    (ordStatusLift o).toStatus = o.toStatus := by
  cases o with
  | none => rfl
  | some s =>
      cases s with
      | inl u => cases u; rfl
      | inr p => rfl

/-- Step `OrdStatus b` across plain run `rn : Reentry.Run` with `mark = true`. -/
def ordStatusStep {b : ℕ} (o : OrdStatus b) (rn : Reentry.Run) : OrdStatus (b + 1) :=
  if rn = .dark then ordStatusLift o
  else if (rn.atSlot 3).live then none
  else
    some (Sum.inr
      (⟨b, Nat.lt_succ_self b⟩, ⟨min 3 (rn.finalBit - 1), by omega⟩, rn.wide))

theorem finalBit_sub_one_le_three {rn : Reentry.Run} (hv : rn.valid) :
    rn.finalBit - 1 ≤ 3 := by
  cases rn <;> simp only [Reentry.Run.valid, Reentry.Run.finalBit] at hv ⊢ <;> omega

theorem ordStatusStep_toStatus {b : ℕ} (o : OrdStatus b) {rn : Reentry.Run} (hv : rn.valid) :
    (ordStatusStep o rn).toStatus = o.toStatus.after b (.plain rn) true := by
  unfold ordStatusStep Reentry.Paired.Status.after
  have hsh : (Reentry.Paired.Choice.plain rn).shape = rn := rfl
  have hrad : (Reentry.Paired.Choice.plain rn).radius = if rn.wide then 2 else 1 := rfl
  rw [hsh, hrad]
  by_cases hd : rn = .dark
  · rw [if_pos hd, if_pos hd, ordStatusLift_toStatus]
  · rw [if_neg hd, if_neg hd]
    by_cases hl : (rn.atSlot 3).live
    · rw [if_pos hl, if_pos hl]; rfl
    · rw [if_neg hl, if_neg hl]
      unfold OrdStatus.toStatus
      dsimp only
      rw [Nat.min_eq_right (finalBit_sub_one_le_three hv)]

/-- Ordinary status carrier trajectory along `R` from `Reentry.Paired.rootGroup K`. -/
def recOrdStatus {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    (b : ℕ) → Fin q → OrdStatus b
  | 0, h => if h ∈ K then none else some (Sum.inl ())
  | b + 1, h =>
      if hb : b < 11 then ordStatusStep (recOrdStatus K R b h) (R ⟨b, hb⟩ h)
      else ordStatusLift (recOrdStatus K R b h)

/-- Status trajectory `g_b(h)` along `R` from `Reentry.Paired.rootGroup K`. -/
def recStatus {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (b : ℕ) (h : Fin q) : Reentry.Paired.Status :=
  (recOrdStatus K R b h).toStatus

theorem recStatus_zero {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (h : Fin q) :
    recStatus K R 0 h = Reentry.Paired.rootGroup K h := by
  unfold recStatus recOrdStatus Reentry.Paired.rootGroup
  split_ifs <;> rfl

theorem recStatus_succ {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    {b : ℕ} (hb : b < 11) (h : Fin q) (hv : (R ⟨b, hb⟩ h).valid) :
    recStatus K R (b + 1) h =
      (recStatus K R b h).after b (.plain (R ⟨b, hb⟩ h)) true := by
  unfold recStatus
  rw [recOrdStatus.eq_2, dif_pos hb]
  exact ordStatusStep_toStatus (recOrdStatus K R b h) hv

theorem recStatus_ordinary {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (b : ℕ) (h : Fin q) :
    Reentry.Paired.ChainHistory.ordinary (recStatus K R b h) :=
  OrdStatus.ordinary (recOrdStatus K R b h)

theorem recRun_valid_of_nonempty {k : Fin 3} {q : ℕ} {z : Reentry.Core k}
    {K : Finset (Fin q)} {R : Fin 11 → Fin q → Reentry.Run}
    {b : ℕ} (hb : b < 11) {h : Fin q}
    (hne : (recSet k z K R (b + 1) h).Nonempty) :
    (R ⟨b, hb⟩ h).valid := by
  obtain ⟨x, hx⟩ := hne
  unfold recSet at hx
  rw [dif_pos hb] at hx
  exact (mem_filter_iff.mp hx).2.1

theorem recStatus_eq_pending_iff {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    ∀ b ≤ 11,
      recStatus K R b h = .pending ↔
        (h ∉ K ∧ ∀ b' : Fin 11, b'.val < b → R b' h = .dark) := by
  intro b
  induction b with
  | zero =>
      intro _
      rw [recStatus_zero]
      unfold Reentry.Paired.rootGroup
      by_cases hk : h ∈ K <;> simp [hk]
  | succ b ih =>
      intro hb11
      have hb : b < 11 := by omega
      unfold recStatus recOrdStatus
      rw [dif_pos hb]
      unfold ordStatusStep
      by_cases hd : R ⟨b, hb⟩ h = .dark
      · rw [if_pos hd, ordStatusLift_toStatus]
        change recStatus K R b h = .pending ↔ _
        rw [ih hb.le]
        refine and_congr_right fun _ => ⟨fun hall b' hb' => ?_, fun hall b' hb' =>
          hall b' (Nat.lt_succ_of_lt hb')⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | heq
        · exact hall b' hlt
        · have hbeq : b' = ⟨b, hb⟩ := Fin.ext heq
          rwa [hbeq]
      · rw [if_neg hd]
        have hnot : OrdStatus.toStatus (j := b + 1)
            (if ((R ⟨b, hb⟩ h).atSlot 3).live then (none : OrdStatus (b + 1))
            else some (Sum.inr (⟨b, Nat.lt_succ_self b⟩,
              ⟨min 3 ((R ⟨b, hb⟩ h).finalBit - 1), by omega⟩,
              (R ⟨b, hb⟩ h).wide))) ≠ Reentry.Paired.Status.pending := by
          split_ifs <;> simp [OrdStatus.toStatus]
        exact ⟨fun hc => (hnot hc).elim,
          fun ⟨_, hall⟩ => (hd (hall ⟨b, hb⟩ (Nat.lt_succ_self b))).elim⟩

/-- Product of run prices for helper `h` across blocks `< n`. -/
def recSlotPrice (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (n : ℕ) : ℚ :=
  ∏ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => b.val < n),
    Reentry.Paired.ChainHistory.price (recStatus K R b.val h) (Event.width k) b.val (.plain (R b h))

/-- Complete 11-block record price `W_R = ∏_h W_h`. -/
def recTotalPrice (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) : ℚ :=
  ∏ h : Fin q, recSlotPrice k K R h 11

theorem recSlotPrice_nonneg (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (n : ℕ) :
    0 ≤ recSlotPrice k K R h n :=
  Finset.prod_nonneg fun _ _ => Reentry.Paired.ChainHistory.pricePos _ _ _ _

theorem recTotalPrice_nonneg (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) :
    0 ≤ recTotalPrice k K R :=
  Finset.prod_nonneg fun h _ => recSlotPrice_nonneg k K R h 11

theorem recSlotPrice_zero (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    recSlotPrice k K R h 0 = 1 := by
  unfold recSlotPrice
  have hemp : (Finset.univ : Finset (Fin 11)).filter (fun b => b.val < 0) = ∅ := by
    ext b; simp
  rw [hemp, Finset.prod_empty]

theorem recSlotPrice_succ (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) {b : ℕ} (hb : b < 11) :
    recSlotPrice k K R h (b + 1) =
      recSlotPrice k K R h b *
        Reentry.Paired.ChainHistory.price (recStatus K R b h) (Event.width k) b
          (.plain (R ⟨b, hb⟩ h)) := by
  unfold recSlotPrice
  have hins : (Finset.univ : Finset (Fin 11)).filter (fun x => x.val < b + 1) =
      insert ⟨b, hb⟩ ((Finset.univ : Finset (Fin 11)).filter (fun x => x.val < b)) := by
    ext x
    simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨b, hb⟩ : Fin 11) ∉
      (Finset.univ : Finset (Fin 11)).filter (fun x => x.val < b) := by
    simp
  rw [hins, Finset.prod_insert hnot, mul_comm]

theorem recSlotPrice_eq_one_of_dark (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (n : ℕ)
    (hdark : ∀ b : Fin 11, b.val < n → R b h = .dark) :
    recSlotPrice k K R h n = 1 := by
  unfold recSlotPrice
  refine Finset.prod_eq_one fun b hb => ?_
  have hd := hdark b (mem_filter_iff.mp hb).2
  rw [hd]
  unfold Reentry.Paired.ChainHistory.price
  exact if_pos rfl

theorem recSet_history (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    ∀ b ≤ 11, (recSet k z K R b h).Nonempty →
      Reentry.Paired.History (Reentry.routeOf k) Prod.fst
        (Contacts.fromRoute (Reentry.coreWord k z))
        (recSet k z K R b h) b
        (Reentry.rootMass (Event.width k) K h * recSlotPrice k K R h b)
        (recStatus K R b h) := by
  intro b
  induction b with
  | zero =>
      intro _ _
      rw [recSlotPrice_zero, mul_one, recStatus_zero]
      exact Reentry.Paired.rootHistory (Reentry.routeOf k) Prod.fst
        (Contacts.fromRoute (Reentry.coreWord k z))
        (width_cases k) (Reentry.canonical k) K h
  | succ b ih =>
      intro hb11 hne
      have hb : b < 11 := by omega
      have hne_prev : (recSet k z K R b h).Nonempty :=
        hne.mono (recSet_subset_prev k z K R b h)
      have hold := ih hb.le hne_prev
      have hv : (R ⟨b, hb⟩ h).valid := recRun_valid_of_nonempty hb hne
      rw [recSlotPrice_succ k K R h hb, ← mul_assoc, recStatus_succ K R hb h hv]
      exact Reentry.Paired.ChainHistory.update (width_cases k) (start_lt k z)
        (fun x _ => by rw [(Reentry.canonical k).1 x]; exact x.1.isLt)
        hb hold (recStatus_ordinary K R b h) (recSet_subset_prev k z K R b h) hne
        (fun x hx => by
          unfold recSet at hx
          rw [dif_pos hb] at hx
          exact ⟨(mem_filter_iff.mp hx).2, trivial⟩)

/-- Helper `h` is late if it starts off the root and stays `.dark` across blocks `0..3`. -/
def isLateSlot {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (h : Fin q) : Prop :=
  h ∉ K ∧ ∀ b : Fin 11, b.val < 4 → R b h = .dark

/-- Helper `h` is quiet if it starts off the root and stays `.dark` across all 11 blocks. -/
def isQuietSlot {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (h : Fin q) : Prop :=
  h ∉ K ∧ ∀ b : Fin 11, R b h = .dark

/-- Count `c` of quiet slots in `(K, R)`. -/
def quietSlotCount {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) : ℕ :=
  (Finset.univ.filter (isQuietSlot K R)).card

theorem recSet_eleven_eq_fullQuietSet (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) {h : Fin q}
    (hq : isQuietSlot K R h) :
    recSet k z K R 11 h = fullQuietSet k z := by
  have hA := Reentry.canonical k
  have hz0 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  ext x
  rw [mem_recSet_eleven_iff]
  unfold Reentry.rootSet fullQuietSet
  simp only [mem_filter_iff, Finset.mem_univ, true_and, hq.1, iff_false]
  constructor
  · rintro ⟨hne0, hall⟩
    refine ⟨fun he => hne0 (Fin.ext (by rw [hA.1 x, hz0, he])), fun b hb => ?_⟩
    have hr := hq.2 ⟨b, hb⟩
    have hm := hall ⟨b, hb⟩
    rwa [hr] at hm
  · rintro ⟨hne, hall⟩
    refine ⟨fun he => hne (Fin.ext (by have := congrArg Fin.val he; rwa [hA.1 x, hz0] at this)),
      fun b => ?_⟩
    rw [hq.2 b]
    exact hall b.val b.isLt

private theorem off_center_of_dark_prefix (k : Fin 3) (z : Reentry.Core k)
    {b₀ : ℕ} (hb₀_pos : 0 < b₀) (hb₀_11 : b₀ ≤ 11) {x : Reentry.Core k}
    (hdark : ∀ b' < b₀,
      Reentry.Models (Reentry.routeOf k x) (Contacts.fromRoute (Reentry.coreWord k z))
        (4 * b') .dark) :
    (Reentry.routeOf k x).site (4 * b₀) ≠
      (Contacts.fromRoute (Reentry.coreWord k z)).site (4 * b₀) := by
  let a := Reentry.routeOf k x
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  have hprev : b₀ - 1 < b₀ := by omega
  have hslot3 : Reentry.slot a w (4 * (b₀ - 1)) 3 = .silent :=
    (hdark (b₀ - 1) hprev).2 3 (by norm_num)
  have hcarry := Reentry.carry a w (4 * (b₀ - 1)) 3
  rw [hslot3] at hcarry
  have hcen4 : (Reentry.slot a w (4 * (b₀ - 1)) 4).central = false := hcarry.symm
  intro heq
  have htime : 4 * (b₀ - 1) + 4 = 4 * b₀ := by omega
  have htrue : (Reentry.slot a w (4 * (b₀ - 1)) 4).central = true :=
    (Reentry.sameCenter a w (4 * (b₀ - 1)) 4).mpr (by rwa [htime])
  rw [hcen4] at htrue
  exact Bool.false_ne_true htrue

theorem recSet_pinned_late_history (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) {h : Fin q}
    (hlate : isLateSlot K R h) (hnq : ¬ isQuietSlot K R h)
    (p₄ : Reentry.Prefix4 k)
    (hne : ((recSet k z K R 11 h).filter (fun x => corePrefix4 k x = p₄)).Nonempty) :
    Reentry.Paired.History (Reentry.routeOf k) Prod.fst
      (Contacts.fromRoute (Reentry.coreWord k z))
      ((recSet k z K R 11 h).filter (fun x => corePrefix4 k x = p₄)) 11
      ((2 : ℚ) ^ 40 * recSlotPrice k K R h 11)
      (recStatus K R 11 h) := by
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  let actSet : Finset (Fin 11) := Finset.univ.filter fun b : Fin 11 => R b h ≠ .dark
  have hact_ne : actSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnq ⟨hlate.1, fun b => ?_⟩
    by_contra hnd
    have hb_mem : b ∈ actSet := mem_filter_iff.mpr ⟨Finset.mem_univ b, hnd⟩
    rw [hemp] at hb_mem
    exact Finset.notMem_empty b hb_mem
  let b₀ : Fin 11 := actSet.min' hact_ne
  have hb₀_mem : b₀ ∈ actSet := Finset.min'_mem actSet hact_ne
  have hb₀_nd : R b₀ h ≠ .dark := (mem_filter_iff.mp hb₀_mem).2
  have hb₀_ge4 : 4 ≤ b₀.val := by
    by_contra hlt4
    exact hb₀_nd (hlate.2 b₀ (by omega))
  have hb₀_dark : ∀ b : Fin 11, b.val < b₀.val → R b h = .dark := by
    intro b hlt
    by_contra hnd
    have hle : b₀ ≤ b := Finset.min'_le actSet b (mem_filter_iff.mpr ⟨Finset.mem_univ b, hnd⟩)
    exact (not_le_of_gt hlt) hle
  let Spin (b : ℕ) : Finset (Reentry.Core k) :=
    (recSet k z K R b h).filter (fun x => corePrefix4 k x = p₄)
  have hSpin_sub : ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → Spin b₂ ⊆ Spin b₁ := by
    intro b₁ b₂ hle x hx
    obtain ⟨hxr, hxp⟩ := mem_filter_iff.mp hx
    exact mem_filter_iff.mpr ⟨recSet_subset_le k z K R hle h hxr, hxp⟩
  have hSpin_ne : ∀ b ≤ 11, (Spin b).Nonempty :=
    fun b hb => hne.mono (hSpin_sub hb)
  have hsp4 : Reentry.Sparse (Reentry.routeOf k) Reentry.blank (Spin b₀.val) 4 ((2 : ℚ) ^ 40) := by
    intro T hT hcond
    have hcard1 : T.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hpx : corePrefix4 k x = p₄ := (mem_filter_iff.mp (hT hx)).2
      have hpy : corePrefix4 k y = p₄ := (mem_filter_iff.mp (hT hy)).2
      have hp_eq : corePrefix4 k x = corePrefix4 k y := hpx.trans hpy.symm
      have hp_fst := congrArg Prod.fst hp_eq
      refine (Reentry.canonical k).2 x y hp_fst (fun i hi => ?_)
      by_cases hi4 : i < 4
      · have hxdir : (Reentry.routeOf k x).dir i = x.2 ⟨i, hi⟩ := by
          unfold Reentry.routeOf; try dsimp only; exact dif_pos hi
        have hydir : (Reentry.routeOf k y).dir i = y.2 ⟨i, hi⟩ := by
          unfold Reentry.routeOf; try dsimp only; exact dif_pos hi
        have hbit := congrFun (congrArg Prod.snd hp_eq) ⟨i, hi4⟩
        dsimp only [corePrefix4] at hbit
        rw [hxdir, hydir]
        exact hbit
      · exact (hcond x hx y hy).2 i (by omega) hi
    have h40 : 44 - 4 = 40 := rfl
    rw [h40]
    have hcardq : (T.card : ℚ) ≤ 1 := by exact_mod_cast hcard1
    calc (T.card : ℚ) * (2 : ℚ) ^ 40 ≤ 1 * (2 : ℚ) ^ 40 :=
          mul_le_mul_of_nonneg_right hcardq (by positivity)
      _ = (2 : ℚ) ^ 40 := one_mul _
  have hsame4 : ∀ x ∈ Spin b₀.val, ∀ y ∈ Spin b₀.val,
      (Reentry.routeOf k x).site 4 = (Reentry.routeOf k y).site 4 := by
    intro x hx y hy
    have hpx : corePrefix4 k x = p₄ := (mem_filter_iff.mp hx).2
    have hpy : corePrefix4 k y = p₄ := (mem_filter_iff.mp hy).2
    have hx4 : (Reentry.routeOf k x).site 4 = (Reentry.prefixCursor4 k p₄.1 p₄.2).2 :=
      (routeOf_site4_eq_prefixCursor4_iff k x p₄.1 p₄.2).mpr hpx
    have hy4 : (Reentry.routeOf k y).site 4 = (Reentry.prefixCursor4 k p₄.1 p₄.2).2 :=
      (routeOf_site4_eq_prefixCursor4_iff k y p₄.1 p₄.2).mpr hpy
    exact hx4.trans hy4.symm
  have hoff_b₀ : ∀ x ∈ Spin b₀.val,
      (Reentry.routeOf k x).site (4 * b₀.val) ≠ w.site (4 * b₀.val) := by
    intro x hx
    have hxr : x ∈ recSet k z K R b₀.val h := (mem_filter_iff.mp hx).1
    refine off_center_of_dark_prefix k z (by omega) b₀.isLt.le (fun b' hb' => ?_)
    have hb'_lt11 : b' < 11 := lt_trans hb' b₀.isLt
    have hx_step : x ∈ recSet k z K R (b' + 1) h :=
      recSet_subset_le k z K R (by omega : b' + 1 ≤ b₀.val) h hxr
    unfold recSet at hx_step
    rw [dif_pos hb'_lt11] at hx_step
    have hm := (mem_filter_iff.mp hx_step).2
    rwa [hb₀_dark ⟨b', hb'_lt11⟩ hb'] at hm
  have hm_b₀ : ∀ x ∈ Spin (b₀.val + 1),
      Reentry.Paired.Choice.Matches (Reentry.routeOf k x) w (4 * b₀.val) (.plain (R b₀ h)) := by
    intro x hx
    have hxr : x ∈ recSet k z K R (b₀.val + 1) h := (mem_filter_iff.mp hx).1
    unfold recSet at hxr
    rw [dif_pos b₀.isLt] at hxr
    exact ⟨(mem_filter_iff.mp hxr).2, trivial⟩
  have htr := Reentry.Paired.pinned4Transfer (ch := .plain (R b₀ h)) k z hb₀_ge4 b₀.isLt hsp4 hoff_b₀ hsame4
    (hSpin_sub (Nat.le_succ b₀.val)) (hSpin_ne (b₀.val + 1) b₀.isLt)
    hb₀_nd hm_b₀ (Reentry.Paired.allPaid (.plain (R b₀ h)))
  have hpend_b₀ : recStatus K R b₀.val h = .pending :=
    (recStatus_eq_pending_iff K R h b₀.val b₀.isLt.le).mpr ⟨hlate.1, hb₀_dark⟩
  have hv_b₀ : (R b₀ h).valid :=
    recRun_valid_of_nonempty b₀.isLt ((hSpin_ne (b₀.val + 1) b₀.isLt).mono (filter_subset_iff _))
  have hst_succ : Reentry.Paired.Status.after b₀.val (.plain (R b₀ h)) true .pending =
      recStatus K R (b₀.val + 1) h := by
    rw [recStatus_succ K R b₀.isLt h hv_b₀, hpend_b₀]
  have hpr_succ :
      (2 : ℚ) ^ 40 *
        (Reentry.startRate (Event.width k) b₀.val *
          (((Reentry.Paired.Choice.plain (R b₀ h)).shape.atom 1).copies : ℚ) / 16 *
          (Reentry.Paired.prepaid (Reentry.Paired.Choice.plain (R b₀ h)).radius true : ℚ)) =
      (2 : ℚ) ^ 40 * recSlotPrice k K R h (b₀.val + 1) := by
    rw [recSlotPrice_succ k K R h b₀.isLt, recSlotPrice_eq_one_of_dark k K R h b₀.val hb₀_dark,
      one_mul, hpend_b₀]
    unfold Reentry.Paired.ChainHistory.price Reentry.Paired.ChainHistory.rateAt Reentry.Paired.prepaid
    have hsh : (Reentry.Paired.Choice.plain (R b₀ h)).shape = R b₀ h := rfl
    rw [hsh, if_neg hb₀_nd]
    simp only [ite_true, Nat.cast_one, mul_one]
  rw [hst_succ, hpr_succ] at htr
  have htail : ∀ b, b₀.val + 1 ≤ b → b ≤ 11 →
      Reentry.Paired.History (Reentry.routeOf k) Prod.fst w (Spin b) b
        ((2 : ℚ) ^ 40 * recSlotPrice k K R h b) (recStatus K R b h) := by
    intro b hlo
    induction b, hlo using Nat.le_induction with
    | base => intro _; exact htr
    | succ b _ ih =>
        intro hb11
        have hb : b < 11 := by omega
        have hold := ih hb.le
        have hv : (R ⟨b, hb⟩ h).valid :=
          recRun_valid_of_nonempty hb ((hSpin_ne (b + 1) hb11).mono (filter_subset_iff _))
        rw [recSlotPrice_succ k K R h hb, ← mul_assoc, recStatus_succ K R hb h hv]
        exact Reentry.Paired.ChainHistory.update (width_cases k) (start_lt k z)
          (fun x _ => by rw [(Reentry.canonical k).1 x]; exact x.1.isLt)
          hb hold (recStatus_ordinary K R b h) (hSpin_sub (Nat.le_succ b))
          (hSpin_ne (b + 1) hb11) (fun x hx => by
            have hxr : x ∈ recSet k z K R (b + 1) h := (mem_filter_iff.mp hx).1
            unfold recSet at hxr
            rw [dif_pos hb] at hxr
            exact ⟨(mem_filter_iff.mp hxr).2, trivial⟩)
  exact htail 11 b₀.isLt le_rfl

/-- Suffix representative set on an active slot `h` (`¬ isQuietSlot K R h`). -/
def activeRepSet (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    Finset (Reentry.Core k) :=
  let S₀ := recSet k z K R 11 h
  match recStatus K R 11 h with
  | .centered =>
      if hne : S₀.Nonempty then {hne.choose} else {z}
  | .pending => {z}
  | .released a i _ _ =>
      let r_rel := 4 * a + i + 1
      let sfx (x : Reentry.Core k) : Reentry.Bits (44 - r_rel) :=
        Reentry.read (Reentry.routeOf k x) r_rel (44 - r_rel)
      (S₀.image sfx).image fun u =>
        if hne : (S₀.filter (fun x => sfx x = u)).Nonempty then hne.choose else z

/-- Slot mode in `recordWitness` (`quiet` on quiet slots, `history` on active slots). -/
def recordSlotMode {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (h : Fin q) : SlotModeV2 :=
  if isQuietSlot K R h then SlotModeV2.quiet else SlotModeV2.history

/-- Representative helper set in `recordWitness` (`fullQuietSet` on quiet slots, `activeRepSet` otherwise). -/
def recordSlotSet (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    Finset (Reentry.Core k) :=
  if isQuietSlot K R h then fullQuietSet k z else activeRepSet k z K R h

/-- Single `(history, quiet)` terminal witness `w_R : WitnessV2 k q 11` for record `R`. -/
def recordWitness (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    WitnessV2 k q 11 :=
  (z, recOrdStatus K R 11, recordSlotMode K R, recordSlotSet k z K R,
    fun _ _ => ∅, fun _ _ => ∅)

private theorem recordSlotMode_ne_pairFst {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (m : Fin 4) :
    recordSlotMode K R h ≠ SlotModeV2.pairFst m := by
  unfold recordSlotMode
  split_ifs <;> simp [SlotModeV2.quiet, SlotModeV2.history, SlotModeV2.pairFst]

private theorem recordSlotMode_ne_pairSnd {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) (m : Fin 4) :
    recordSlotMode K R h ≠ SlotModeV2.pairSnd m := by
  unfold recordSlotMode
  split_ifs <;> simp [SlotModeV2.quiet, SlotModeV2.history, SlotModeV2.pairSnd]

theorem recordWitness_activePairs_empty (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    activePairSlots (recordWitness k z K R) = ∅ := by
  unfold activePairSlots
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨h, hh⟩ := (mem_filter_iff.mp hm).2
  exact recordSlotMode_ne_pairFst K R h m (mem_filter_iff.mp hh).2

theorem recordWitness_nPend (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    witnessNPend (recordWitness k z K R) = quietSlotCount K R := by
  unfold witnessNPend quietSlotCount
  rw [recordWitness_activePairs_empty, Finset.card_empty, Nat.add_zero]
  refine congrArg Finset.card (filter_congr_iff fun h _ => ?_)
  dsimp only [recordWitness, recordSlotMode]
  by_cases hq : isQuietSlot K R h
  · rw [if_pos hq]; simp [hq]
  · rw [if_neg hq]; simp [hq, SlotModeV2.history, SlotModeV2.quiet]

theorem recordWitness_support (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    witnessSupport k (recordWitness k z K R) =
      Fintype.piFinset (recordSlotSet k z K R) := by
  ext a
  simp only [witnessSupport, inWitnessSupport, mem_filter_iff, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, recordWitness_activePairs_empty]
  have hisSingle : ∀ h : Fin q, SlotModeV2.isSingle (recordSlotMode K R h) = true := by
    intro h
    unfold recordSlotMode SlotModeV2.isSingle
    split_ifs <;> decide
  exact ⟨fun ⟨h1, _⟩ h => h1 h (hisSingle h),
    fun hall => ⟨fun h _ => hall h, fun m hm => (Finset.notMem_empty m hm).elim⟩⟩

private theorem minSparseMass_singleton (k : Fin 3) (x₀ : Reentry.Core k) (d : ℕ) :
    minSparseMass (Reentry.routeOf k) Reentry.blank {x₀} d = (2 : ℚ≥0) ^ (44 - d) := by
  apply le_antisymm
  · unfold minSparseMass
    refine Finset.sup_le fun T hT => ?_
    have hsub : T ⊆ {x₀} := (mem_sparseSets _ _ _ _ T).mp hT |>.1
    have hc : (T.card : ℚ≥0) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d)
        ≤ 1 * (2 : ℚ≥0) ^ (44 - d) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2 : ℚ≥0) ^ (44 - d) := one_mul _
  · have hmem : ({x₀} : Finset (Reentry.Core k)) ∈
        sparseSets (Reentry.routeOf k) Reentry.blank {x₀} d := by
      rw [mem_sparseSets]
      refine ⟨Finset.Subset.refl _, fun x hx y hy => ⟨rfl, fun i _ _ => ?_⟩⟩
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    have hle := Finset.le_sup
      (f := fun T : Finset (Reentry.Core k) => (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d)) hmem
    calc (2 : ℚ≥0) ^ (44 - d)
        = (({x₀} : Finset (Reentry.Core k)).card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d) := by simp
      _ ≤ _ := hle

private theorem activeRepSet_props (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) {h : Fin q}
    (hnq : ¬ isQuietSlot K R h)
    (hne : (recSet k z K R 11 h).Nonempty) :
    let w := Contacts.fromRoute (Reentry.coreWord k z)
    let g := recStatus K R 11 h
    let S_rep := activeRepSet k z K R h
    let D : ℚ := (minHistoryMass k 11 S_rep g : ℚ)
    g ≠ .pending ∧ S_rep.Nonempty ∧ 0 < D ∧
      Reentry.Paired.History (Reentry.routeOf k) Prod.fst w S_rep 11 D g ∧
      ∀ (S' : Finset (Reentry.Core k)) (M' : ℚ),
        S' ⊆ recSet k z K R 11 h →
        Reentry.Paired.History (Reentry.routeOf k) Prod.fst w S' 11 M' g →
        ∀ (G : Site → ℚ), (∀ s, 0 ≤ G s) →
          (∑ x ∈ S', G ((Reentry.routeOf k x).site 44)) ≤
            (M' / D) * ∑ y ∈ S_rep, G ((Reentry.routeOf k y).site 44) := by
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  let S₀ := recSet k z K R 11 h
  have hH₀ := recSet_history k z K R h 11 le_rfl hne
  have hg_np : recStatus K R 11 h ≠ .pending := by
    intro hp
    have ⟨hnK, hall⟩ := (recStatus_eq_pending_iff K R h 11 le_rfl).mp hp
    exact hnq ⟨hnK, fun b => hall b b.isLt⟩
  have hord := recStatus_ordinary K R 11 h
  rcases hg : recStatus K R 11 h with _ | _ | ⟨a, i, rad, mark⟩
  · -- Case 1: .centered
    have hrep_eq : activeRepSet k z K R h = {hne.choose} := by
      simp only [activeRepSet, hg, dif_pos hne]
    have hx₀_mem : hne.choose ∈ S₀ := hne.choose_spec
    have hx₀_site : (Reentry.routeOf k hne.choose).site 44 = w.site 44 := by
      have hH₀' := hH₀
      rw [hg] at hH₀'
      exact (hH₀'.1 hne.choose hx₀_mem).mpr rfl
    have hmass1 : minHistoryMass k 11 {hne.choose} .centered = 1 := by
      unfold minHistoryMass
      rw [minSparseMass_singleton]
      try norm_num
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · rw [hrep_eq]; exact Finset.singleton_nonempty _
    · rw [hrep_eq, hmass1]; try norm_num
    · rw [hrep_eq]
      refine ⟨fun x hx => ?_, sparse_minSparseMass _ _ _ _⟩
      rw [Finset.mem_singleton.mp hx]
      exact ⟨fun _ => rfl, fun _ => hx₀_site⟩
    · intro S' M' _ hH' G hG_nn
      rw [hrep_eq, hmass1, NNRat.cast_one, div_one, Finset.sum_singleton, hx₀_site]
      have hsite' : ∀ x ∈ S', (Reentry.routeOf k x).site 44 = w.site 44 :=
        fun x hx => (hH'.1 x hx).mpr rfl
      rw [Finset.sum_congr rfl (fun x hx => congrArg G (hsite' x hx)),
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (history_card k z S' .centered M' hH') (hG_nn _)
  · -- Case 2: .pending (impossible)
    exact (hg_np hg).elim
  · -- Case 3: .released a i rad mark
    rw [hg] at hord hH₀
    obtain ⟨_, rfl⟩ := hord
    obtain ⟨hcen₀, _, ha11, hi4, havail, hrel₀, hsame₀⟩ := hH₀
    let r_rel := 4 * a + i + 1
    have hr_le44 : r_rel ≤ 44 := by dsimp only [r_rel]; omega
    let sfx (x : Reentry.Core k) : Reentry.Bits (44 - r_rel) :=
      Reentry.read (Reentry.routeOf k x) r_rel (44 - r_rel)
    let U := S₀.image sfx
    let rep (u : Reentry.Bits (44 - r_rel)) : Reentry.Core k :=
      if hne_u : (S₀.filter (fun x => sfx x = u)).Nonempty then hne_u.choose else z
    have hrep_spec : ∀ u ∈ U, rep u ∈ S₀ ∧ sfx (rep u) = u := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hne_u : (S₀.filter (fun y => sfx y = sfx x)).Nonempty :=
        ⟨x, mem_filter_iff.mpr ⟨hx, rfl⟩⟩
      have hch := hne_u.choose_spec
      dsimp only [rep]
      rw [dif_pos hne_u]
      exact mem_filter_iff.mp hch
    have hrep_eq : activeRepSet k z K R h = U.image rep := by
      simp only [activeRepSet, hg]
      try rfl
    have hrep_sub : U.image rep ⊆ S₀ := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact (hrep_spec u hu).1
    have hU_ne : U.Nonempty := hne.image sfx
    have hrep_ne : (U.image rep).Nonempty := hU_ne.image rep
    have hrep_inj : Set.InjOn rep ↑U := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hs₁ := (hrep_spec u₁ (Finset.mem_coe.mp hu₁)).2
      have hs₂ := (hrep_spec u₂ (Finset.mem_coe.mp hu₂)).2
      rw [← hs₁, ← hs₂, heq]
    have hmin_mass : minHistoryMass k 11 (U.image rep) (.released a i rad true) =
        (2 : ℚ≥0) ^ (44 - r_rel) := by
      unfold minHistoryMass Reentry.Paired.prepaid
      simp only [ite_true, Nat.cast_one, one_mul]
      change minSparseMass (Reentry.routeOf k) Reentry.blank (U.image rep) r_rel =
        (2 : ℚ≥0) ^ (44 - r_rel)
      apply le_antisymm
      · unfold minSparseMass
        refine Finset.sup_le fun T hT => ?_
        obtain ⟨hT_sub, hT_cond⟩ := (mem_sparseSets _ _ _ _ T).mp hT
        have hT1 : T.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (hT_sub hy₁)
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (hT_sub hy₂)
          have hsfx_eq : sfx (rep u₁) = sfx (rep u₂) := by
            funext j
            unfold sfx Reentry.read
            exact (hT_cond (rep u₁) hy₁ (rep u₂) hy₂).2 (r_rel + j.val)
              (Nat.le_add_right _ _) (by have := j.isLt; omega)
          have hu_eq : u₁ = u₂ := by
            rw [← (hrep_spec u₁ hu₁).2, ← (hrep_spec u₂ hu₂).2, hsfx_eq]
          rw [hu_eq]
        have hc : (T.card : ℚ≥0) ≤ 1 := by exact_mod_cast hT1
        calc (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - r_rel)
            ≤ 1 * (2 : ℚ≥0) ^ (44 - r_rel) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (2 : ℚ≥0) ^ (44 - r_rel) := one_mul _
      · obtain ⟨y₀, hy₀⟩ := hrep_ne
        have hmem : ({y₀} : Finset (Reentry.Core k)) ∈
            sparseSets (Reentry.routeOf k) Reentry.blank (U.image rep) r_rel := by
          rw [mem_sparseSets]
          refine ⟨Finset.singleton_subset_iff.mpr hy₀, fun x hx y hy => ⟨rfl, fun _ _ _ => ?_⟩⟩
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        have hle := Finset.le_sup
          (f := fun T : Finset (Reentry.Core k) =>
            (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - r_rel)) hmem
        calc (2 : ℚ≥0) ^ (44 - r_rel)
            = (({y₀} : Finset (Reentry.Core k)).card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - r_rel) := by simp
          _ ≤ _ := hle
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · rw [hrep_eq]; exact hrep_ne
    · rw [hrep_eq, hmin_mass]; push_cast; positivity
    · rw [hrep_eq]
      refine ⟨fun y hy => hcen₀ y (hrep_sub hy), ?_, ha11, hi4, havail,
        fun y hy => hrel₀ y (hrep_sub hy),
        fun y₁ hy₁ y₂ hy₂ => hsame₀ y₁ (hrep_sub hy₁) y₂ (hrep_sub hy₂)⟩
      unfold Reentry.Paired.prepaid
      simp only [ite_true, Nat.cast_one, div_one]
      unfold minHistoryMass Reentry.Paired.prepaid
      simp only [ite_true, Nat.cast_one, one_mul]
      exact sparse_minSparseMass _ _ _ _
    · intro S' M' hS'_sub hH' G hG_nn
      rw [hrep_eq, hmin_mass]
      push_cast
      have hsp' : Reentry.Sparse (Reentry.routeOf k) Reentry.blank S' r_rel M' := by
        have h1 := hH'.2.1
        unfold Reentry.Paired.prepaid at h1
        simpa using h1
      have hfib_sum : (∑ x ∈ S', G ((Reentry.routeOf k x).site 44)) =
          ∑ u ∈ U, ∑ x ∈ S'.filter (fun x => sfx x = u), G ((Reentry.routeOf k x).site 44) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun x hx => Finset.mem_image_of_mem sfx (hS'_sub hx)) _
      rw [hfib_sum, Finset.sum_image hrep_inj, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hsite_eq : ∀ x ∈ S'.filter (fun x => sfx x = u),
          (Reentry.routeOf k x).site 44 = (Reentry.routeOf k (rep u)).site 44 := by
        intro x hx
        obtain ⟨hxS', hxsfx⟩ := mem_filter_iff.mp hx
        have hxS₀ : x ∈ S₀ := hS'_sub hxS'
        obtain ⟨hrepS₀, hrepsfx⟩ := hrep_spec u hu
        have hpos_x := Reentry.position (Reentry.routeOf k x) r_rel (44 - r_rel)
        have hpos_r := Reentry.position (Reentry.routeOf k (rep u)) r_rel (44 - r_rel)
        have hadd44 : r_rel + (44 - r_rel) = 44 := Nat.add_sub_of_le hr_le44
        rw [hadd44] at hpos_x hpos_r
        have hs_eq : ((Reentry.routeOf k x).site r_rel).val =
            ((Reentry.routeOf k (rep u)).site r_rel).val :=
          congrArg Fin.val (hsame₀ x hxS₀ (rep u) hrepS₀)
        have hrd_eq : Reentry.read (Reentry.routeOf k x) r_rel (44 - r_rel) =
            Reentry.read (Reentry.routeOf k (rep u)) r_rel (44 - r_rel) :=
          hxsfx.trans hrepsfx.symm
        apply Fin.ext
        rw [hpos_x, hpos_r, hs_eq, hrd_eq]
      rw [Finset.sum_congr rfl (fun x hx => congrArg G (hsite_eq x hx)),
        Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((S'.filter (fun x => sfx x = u)).card : ℚ) ≤
          M' / (2 : ℚ) ^ (44 - r_rel) := by
        rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (44 - r_rel))]
        refine hsp' _ (filter_subset_iff S') (fun x hx y hy => ⟨rfl, fun idx hlo hhi => ?_⟩)
        have hxs := (mem_filter_iff.mp hx).2
        have hys := (mem_filter_iff.mp hy).2
        have hj := congrFun (hxs.trans hys.symm) ⟨idx - r_rel, by omega⟩
        unfold sfx Reentry.read at hj
        try dsimp only at hj
        rwa [show r_rel + (idx - r_rel) = idx by omega] at hj
      exact mul_le_mul_of_nonneg_right hcard_le (hG_nn _)

/-- `recordWitness k z K R` is a valid terminal `WitnessV2` whenever every slot of `R` is nonempty. -/
theorem recordWitness_valid (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty) :
    validWitnessV2 k q 11 (statusToMix 11 (recStatus K R 11)) (recordWitness k z K R) := by
  refine ⟨rfl, fun h => ?_, fun m => Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [recordWitness, recordSlotMode, recordSlotSet]
    change ((if isQuietSlot K R h then SlotModeV2.quiet else SlotModeV2.history) =
        SlotModeV2.history → _) ∧ _
    by_cases hq : isQuietSlot K R h
    · rw [if_pos hq]
      refine ⟨fun hc => by simp [SlotModeV2.quiet, SlotModeV2.history] at hc,
        fun _ => ⟨(recStatus_eq_pending_iff K R h 11 le_rfl).mpr ⟨hq.1, fun b _ => hq.2 b⟩, ?_⟩,
        fun hc => by simp [SlotModeV2.quiet, SlotModeV2.pinned4] at hc⟩
      rw [if_pos hq]
      exact fullQuietSet_quietHistory k z
    · rw [if_neg hq]
      obtain ⟨hnp, hrep_ne, _, hH_rep, _⟩ := activeRepSet_props k z K R hq (hne h)
      refine ⟨fun _ => ?_,
        fun hc => by simp [SlotModeV2.history, SlotModeV2.quiet] at hc,
        fun hc => by simp [SlotModeV2.history, SlotModeV2.pinned4] at hc⟩
      rw [if_neg hq]
      exact ⟨hnp, hrep_ne, hH_rep⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro h hh
    exact recordSlotMode_ne_pairFst K R h m (mem_filter_iff.mp hh).2
  · apply Finset.eq_empty_of_forall_notMem
    intro h hh
    exact recordSlotMode_ne_pairSnd K R h m (mem_filter_iff.mp hh).2

/-! ### Section 2: Coordinate Replacement on `piFinset` and Equation (2) (`pairs_record_bound`) -/

/-- Per-slot denominator `D_h > 0` matching `(witnessDen / rho^nPend)` of `recordWitness`. -/
private def slotRepDen (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) : ℚ :=
  if isQuietSlot K R h then
    ((39 : ℚ) / 40) * (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44)
  else
    (minHistoryMass k 11 (activeRepSet k z K R h) (recStatus K R 11 h) : ℚ)

/-- Per-slot numerator weight `N_h * W_h * (if quiet then 39/40 else 1)`. -/
private def slotNumFactor (k : Fin 3) {q : ℕ}
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) : ℚ :=
  Reentry.rootMass (Event.width k) K h * recSlotPrice k K R h 11 *
    (if isQuietSlot K R h then (39 : ℚ) / 40 else 1)

private theorem slotNumFactor_nonneg (k : Fin 3) {q : ℕ}
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (h : Fin q) :
    0 ≤ slotNumFactor k K R h := by
  unfold slotNumFactor Reentry.rootMass
  refine mul_nonneg (mul_nonneg ?_ (recSlotPrice_nonneg k K R h 11)) ?_
  · split_ifs <;> positivity
  · split_ifs <;> norm_num

private theorem prod_slotNumFactor_eq (k : Fin 3) {q : ℕ}
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    (∏ h : Fin q, slotNumFactor k K R h) =
      (∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
        recTotalPrice k K R * ((39 : ℚ) / 40) ^ quietSlotCount K R := by
  unfold slotNumFactor recTotalPrice quietSlotCount
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private theorem inv_prod_slotRepDen_eq (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    (∏ h : Fin q, (1 / slotRepDen k z K R h)) =
      ((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
        (witnessDen k (recordWitness k z K R) : ℚ) := by
  rw [recordWitness_nPend]
  have hden : (witnessDen k (recordWitness k z K R) : ℚ) =
      ∏ h : Fin q, (if isQuietSlot K R h then ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44
        else (minHistoryMass k 11 (activeRepSet k z K R h) (recStatus K R 11 h) : ℚ)) := by
    unfold witnessDen
    dsimp only
    rw [recordWitness_activePairs_empty, Finset.card_empty, pow_zero, mul_one, NNRat.cast_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    have hmode : (recordWitness k z K R).2.2.1 h = recordSlotMode K R h := rfl
    have hset : (recordWitness k z K R).2.2.2.1 h = recordSlotSet k z K R h := rfl
    have hst : ((recordWitness k z K R).2.1 h).toStatus = recStatus K R 11 h := rfl
    rw [hmode, hset, hst]
    by_cases hq : isQuietSlot K R h
    · have h1 : recordSlotMode K R h = SlotModeV2.quiet := if_pos hq
      rw [h1, if_neg (by decide : SlotModeV2.quiet ≠ SlotModeV2.history),
        if_pos (rfl : SlotModeV2.quiet = SlotModeV2.quiet), if_pos hq]
      rw [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_natCast, NNRat.cast_ofNat]
    · have h1 : recordSlotMode K R h = SlotModeV2.history := if_neg hq
      rw [h1, if_pos (rfl : SlotModeV2.history = SlotModeV2.history), recordSlotSet, if_neg hq,
        if_neg hq]
  rw [hden, NNRat.cast_pow, coe_rhoNN]
  have hrho_pow : rho ^ quietSlotCount K R =
      ∏ h : Fin q, if isQuietSlot K R h then rho else 1 := by
    unfold quietSlotCount
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hrho_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  unfold slotRepDen
  by_cases hq : isQuietSlot K R h
  · rw [if_pos hq, if_pos hq, if_pos hq]
    unfold rho
    have hu1_pos : (0 : ℚ) < ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 := by
      have hw : 0 < Event.width k - 1 :=
        (by decide +kernel : ∀ k' : Fin 3, 0 < Event.width k' - 1) k
      exact mul_pos (Nat.cast_pos.mpr hw) (by positivity)
    field_simp
    try ring
  · rw [if_neg hq, if_neg hq, if_neg hq]

private theorem slot_unrestricted_le (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty) (h : Fin q)
    (G : Site → ℚ) (hG_nn : ∀ s, 0 ≤ G s) :
    (∑ x ∈ recSet k z K R 11 h, G ((Reentry.routeOf k x).site 44)) ≤
      (slotNumFactor k K R h * (1 / slotRepDen k z K R h)) *
        ∑ y ∈ recordSlotSet k z K R h, G ((Reentry.routeOf k y).site 44) := by
  unfold slotNumFactor slotRepDen recordSlotSet
  by_cases hq : isQuietSlot K R h
  · rw [if_pos hq, if_pos hq, if_pos hq, recSet_eleven_eq_fullQuietSet k z K R hq]
    have hrm : Reentry.rootMass (Event.width k) K h =
        ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 := by
      unfold Reentry.rootMass; exact if_neg hq.1
    have hpr1 : recSlotPrice k K R h 11 = 1 :=
      recSlotPrice_eq_one_of_dark k K R h 11 (fun b _ => hq.2 b)
    rw [hrm, hpr1, mul_one]
    have hden_pos : (0 : ℚ) < ((39 : ℚ) / 40) *
        (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) := by
      have hw : 0 < Event.width k - 1 :=
        (by decide +kernel : ∀ k' : Fin 3, 0 < Event.width k' - 1) k
      exact mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hw) (by positivity))
    have hone : (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 * ((39 : ℚ) / 40)) *
        (1 / (((39 : ℚ) / 40) * (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44))) = 1 := by
      rw [mul_comm (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) ((39 : ℚ) / 40),
        mul_one_div_cancel hden_pos.ne']
    rw [hone, one_mul]
  · rw [if_neg hq, if_neg hq, if_neg hq, mul_one]
    obtain ⟨_, _, _, _, hdom⟩ := activeRepSet_props k z K R hq (hne h)
    have hH := recSet_history k z K R h 11 le_rfl (hne h)
    have hd := hdom (recSet k z K R 11 h)
      (Reentry.rootMass (Event.width k) K h * recSlotPrice k K R h 11)
      (Finset.Subset.refl _) hH G hG_nn
    rwa [div_eq_mul_one_div] at hd

private theorem slot_pinned_late_le (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty) {h : Fin q}
    (hlate : isLateSlot K R h) (p₄ : Reentry.Prefix4 k)
    (G : Site → ℚ) (hG_nn : ∀ s, 0 ≤ G s)
    (hflat : ∀ s, s ≠ (Contacts.fromRoute (Reentry.coreWord k z)).site 44 →
      s ∉ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44) →
      G s = G ((Contacts.fromRoute (Reentry.coreWord k z)).site 44 + 1))
    (hmono : ∀ v ∈ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44),
      G ((Contacts.fromRoute (Reentry.coreWord k z)).site 44 + 1) ≤ G v) :
    (∑ x ∈ (recSet k z K R 11 h).filter (fun x => corePrefix4 k x = p₄),
        G ((Reentry.routeOf k x).site 44)) ≤
      (slotNumFactor k K R h * (1 / slotRepDen k z K R h) * pairEtaOf k) *
        ∑ y ∈ recordSlotSet k z K R h, G ((Reentry.routeOf k y).site 44) := by
  unfold slotNumFactor slotRepDen recordSlotSet
  by_cases hq : isQuietSlot K R h
  · rw [if_pos hq, if_pos hq, if_pos hq, recSet_eleven_eq_fullQuietSet k z K R hq]
    have hrm : Reentry.rootMass (Event.width k) K h =
        ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 := by
      unfold Reentry.rootMass; exact if_neg hq.1
    have hpr1 : recSlotPrice k K R h 11 = 1 :=
      recSlotPrice_eq_one_of_dark k K R h 11 (fun b _ => hq.2 b)
    rw [hrm, hpr1, mul_one]
    have hden_pos : (0 : ℚ) < ((39 : ℚ) / 40) *
        (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) := by
      have hw : 0 < Event.width k - 1 :=
        (by decide +kernel : ∀ k' : Fin 3, 0 < Event.width k' - 1) k
      exact mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hw) (by positivity))
    have hone : (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 * ((39 : ℚ) / 40)) *
        (1 / (((39 : ℚ) / 40) * (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44))) = 1 := by
      rw [mul_comm (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) ((39 : ℚ) / 40),
        mul_one_div_cancel hden_pos.ne']
    rw [hone, one_mul]
    exact pinnedQuiet_sum_le k z p₄ G (hG_nn _) hflat hmono
  · rw [if_neg hq, if_neg hq, if_neg hq, mul_one]
    let T_pin := (recSet k z K R 11 h).filter (fun x => corePrefix4 k x = p₄)
    have hsum_nn : 0 ≤ ∑ y ∈ activeRepSet k z K R h, G ((Reentry.routeOf k y).site 44) :=
      Finset.sum_nonneg fun _ _ => hG_nn _
    obtain ⟨_, _, hD_pos, _, hdom⟩ := activeRepSet_props k z K R hq (hne h)
    by_cases hT_ne : T_pin.Nonempty
    · have hH_pin := recSet_pinned_late_history k z K R hlate hq p₄ hT_ne
      have hd := hdom T_pin ((2 : ℚ) ^ 40 * recSlotPrice k K R h 11)
        (filter_subset_iff _) hH_pin G hG_nn
      have hrm : Reentry.rootMass (Event.width k) K h =
          ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 := by
        unfold Reentry.rootMass; exact if_neg hlate.1
      have hrm_pos : (0 : ℚ) < ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 := by
        have hw : 0 < Event.width k - 1 :=
        (by decide +kernel : ∀ k' : Fin 3, 0 < Event.width k' - 1) k
        exact mul_pos (Nat.cast_pos.mpr hw) (by positivity)
      have heta_id : Reentry.rootMass (Event.width k) K h * pairEtaOf k = rho * (2 : ℚ) ^ 40 := by
        rw [hrm]
        unfold pairEtaOf
        exact mul_div_cancel₀ _ hrm_pos.ne'
      have h240_le : (2 : ℚ) ^ 40 ≤ Reentry.rootMass (Event.width k) K h * pairEtaOf k := by
        rw [heta_id]
        unfold rho
        norm_num
      have hcoef_le : ((2 : ℚ) ^ 40 * recSlotPrice k K R h 11) /
          (minHistoryMass k 11 (activeRepSet k z K R h) (recStatus K R 11 h) : ℚ) ≤
          Reentry.rootMass (Event.width k) K h * recSlotPrice k K R h 11 *
            (1 / (minHistoryMass k 11 (activeRepSet k z K R h) (recStatus K R 11 h) : ℚ)) *
            pairEtaOf k := by
        have hmul := mul_le_mul_of_nonneg_right h240_le (recSlotPrice_nonneg k K R h 11)
        have hdiv := div_le_div_of_nonneg_right hmul hD_pos.le
        refine hdiv.trans (le_of_eq ?_)
        ring
      exact hd.trans (mul_le_mul_of_nonneg_right hcoef_le hsum_nn)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
      change (∑ x ∈ T_pin, G ((Reentry.routeOf k x).site 44)) ≤ _
      rw [hT_ne, Finset.sum_empty]
      have hrm_nn : 0 ≤ Reentry.rootMass (Event.width k) K h := by
        unfold Reentry.rootMass; split_ifs <;> positivity
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg hrm_nn (recSlotPrice_nonneg k K R h 11))
            (one_div_nonneg.mpr hD_pos.le))
          (pairEtaOf_nonneg k))
        hsum_nn

private theorem sum_piFinset_split_at {k : Fin 3} {q : ℕ} (z₀ : Reentry.Core k)
    (A : Fin q → Finset (Reentry.Core k)) (j : Fin q)
    (Φ : (Fin q → Reentry.Core k) → ℚ) :
    (∑ a ∈ Fintype.piFinset A, Φ a) =
      ∑ a₀ ∈ Fintype.piFinset (Function.update A j {z₀}),
        ∑ x ∈ A j, Φ (Function.update a₀ j x) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun a => (Function.update a j z₀, a j))
    (fun p => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ha j⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij, ha i]
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at hp1 ⊢
    intro i
    by_cases hij : i = j
    · subst hij; simpa using hp2
    · simpa [Function.update_of_ne hij] using hp1 i
  · intro a _
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  · intro p hp
    obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
    have hpj : p.1 j = z₀ := by
      have h1 := Fintype.mem_piFinset.mp hp1 j
      simpa using h1
    apply Prod.ext
    · funext i
      by_cases hij : i = j
      · subst hij; simp [hpj]
      · simp [Function.update_of_ne hij]
    · simp
  · intro a _
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]

private theorem sitesOf_update {k : Fin 3} {q : ℕ} (a : Fin q → Reentry.Core k)
    (j : Fin q) (x : Reentry.Core k) :
    Reentry.sitesOf (Reentry.routeOf k) (Function.update a j x) =
      Function.update (Reentry.sitesOf (Reentry.routeOf k) a) j
        ((Reentry.routeOf k x).site 44) := by
  funext i
  unfold Reentry.sitesOf
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

/-- Equation (2): one terminal witness `recordWitness k z K R` dominates any flat monotone guard
    test `F` under `b = ps.length` disjoint prefix-agreement pairs with late second coordinates. -/
theorem pairs_record_bound (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (F : (Fin q → Site) → ℚ)
    (hFl : Reentry.FlatFn ((Contacts.fromRoute (Reentry.coreWord k z)).site 44) F)
    (ps : List (Fin q × Fin q))
    (hnodup : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (hlate : ∀ p ∈ ps, isLateSlot K R p.2) :
    (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
      if ∀ p ∈ ps, corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
      then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
    ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
      recTotalPrice k K R *
      ((39 : ℚ) / 40) ^ quietSlotCount K R *
      (pairEtaOf k) ^ ps.length) *
    (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
      (witnessDen k (recordWitness k z K R) : ℚ) *
      ∑ a' ∈ witnessSupport k (recordWitness k z K R),
        F (Reentry.sitesOf (Reentry.routeOf k) a')) := by
  by_cases hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty
  · let Cslot (h : Fin q) : ℚ := slotNumFactor k K R h * (1 / slotRepDen k z K R h)
    have hCslot_nn : ∀ h : Fin q, 0 ≤ Cslot h := by
      intro h
      refine mul_nonneg (slotNumFactor_nonneg k K R h) (one_div_nonneg.mpr ?_)
      unfold slotRepDen
      split_ifs with hq
      · positivity
      · exact (activeRepSet_props k z K R hq (hne h)).2.2.1.le
    -- Step 2a: peel off all paired late second coordinates in `ps`, tracking unsolved slots `U`
    have hpeel_pairs :
        ∀ (qs : List (Fin q × Fin q)) (U : Finset (Fin q)),
          (qs.flatMap fun p => [p.1, p.2]).Nodup →
          (∀ p ∈ qs, isLateSlot K R p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U) →
          (∑ a ∈ Fintype.piFinset
              (fun h => if h ∈ U then recSet k z K R 11 h else recordSlotSet k z K R h),
            if ∀ p ∈ qs, corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
            then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
          ((∏ h ∈ U, Cslot h) * (pairEtaOf k) ^ qs.length) *
            ∑ a' ∈ Fintype.piFinset (recordSlotSet k z K R),
              F (Reentry.sitesOf (Reentry.routeOf k) a') := by
      intro qs
      induction qs with
      | nil =>
          intro U _ _
          simp only [List.length_nil, pow_zero, mul_one, List.not_mem_nil, IsEmpty.forall_iff,
            implies_true, ite_true]
          -- Step 2b: replace remaining unrestricted coordinates `j ∈ U` one by one
          induction U using Finset.induction_on with
          | empty =>
              simp only [Finset.notMem_empty, ite_false, Finset.prod_empty, one_mul]
              exact le_rfl
          | @insert j U' hj ihU =>
              let A₁ (h : Fin q) :=
                if h ∈ insert j U' then recSet k z K R 11 h else recordSlotSet k z K R h
              let A₂ (h : Fin q) :=
                if h ∈ U' then recSet k z K R 11 h else recordSlotSet k z K R h
              have hupd_eq : Function.update A₁ j {z} = Function.update A₂ j {z} := by
                funext i
                by_cases hij : i = j
                · subst hij; simp
                · simp [Function.update_of_ne hij, A₁, A₂, Finset.mem_insert, hij]
              have hA₁_j : A₁ j = recSet k z K R 11 j := if_pos (Finset.mem_insert_self j U')
              have hA₂_j : A₂ j = recordSlotSet k z K R j := if_neg hj
              have hstep :
                  (∑ a ∈ Fintype.piFinset A₁, F (Reentry.sitesOf (Reentry.routeOf k) a)) ≤
                  Cslot j *
                    ∑ a ∈ Fintype.piFinset A₂, F (Reentry.sitesOf (Reentry.routeOf k) a) := by
                rw [sum_piFinset_split_at z A₁ j, sum_piFinset_split_at z A₂ j,
                  hupd_eq, hA₁_j, hA₂_j, Finset.mul_sum]
                refine Finset.sum_le_sum fun a₀ _ => ?_
                let G (s : Site) : ℚ :=
                  F (Function.update (Reentry.sitesOf (Reentry.routeOf k) a₀) j s)
                have hrew1 : ∀ x : Reentry.Core k,
                    F (Reentry.sitesOf (Reentry.routeOf k) (Function.update a₀ j x)) =
                      G ((Reentry.routeOf k x).site 44) :=
                  fun x => by dsimp only [G]; rw [sitesOf_update]
                simp_rw [hrew1]
                exact slot_unrestricted_le k z K R hne j G (fun _ => hFl.nn _)
              rw [Finset.prod_insert hj, mul_assoc]
              exact hstep.trans (mul_le_mul_of_nonneg_left (ihU (fun p hp => by simp at hp)) (hCslot_nn j))
      | cons p₀ qs ih =>
          intro U hnd hall
          simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons] at hnd
          obtain ⟨hp₀_ne, _, ⟨hno2, hnd_qs⟩⟩ :=
            show p₀.1 ≠ p₀.2 ∧
                p₀.1 ∉ (qs.flatMap fun p => [p.1, p.2]) ∧
                p₀.2 ∉ (qs.flatMap fun p => [p.1, p.2]) ∧
                (qs.flatMap fun p => [p.1, p.2]).Nodup from
              ⟨fun e => hnd.1 (List.mem_cons.mpr (Or.inl e)),
               fun hm => hnd.1 (List.mem_cons.mpr (Or.inr hm)),
               hnd.2⟩
          obtain ⟨hp₀_late, _, hp₀_2U⟩ := hall p₀ (List.mem_cons_self ..)
          have hall_qs : ∀ p ∈ qs, isLateSlot K R p.2 ∧ p.1 ∈ U.erase p₀.2 ∧ p.2 ∈ U.erase p₀.2 := by
            intro p hp
            obtain ⟨hl, h1U, h2U⟩ := hall p (List.mem_cons_of_mem _ hp)
            have hmem_flat : p.1 ∈ (qs.flatMap fun q' => [q'.1, q'.2]) ∧
                p.2 ∈ (qs.flatMap fun q' => [q'.1, q'.2]) := by
              constructor
              · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
              · exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
            exact ⟨hl,
              Finset.mem_erase.mpr ⟨fun e => hno2 (e ▸ hmem_flat.1), h1U⟩,
              Finset.mem_erase.mpr ⟨fun e => hno2 (e ▸ hmem_flat.2), h2U⟩⟩
          let A₁ (h : Fin q) :=
            if h ∈ U then recSet k z K R 11 h else recordSlotSet k z K R h
          let A₂ (h : Fin q) :=
            if h ∈ U.erase p₀.2 then recSet k z K R 11 h else recordSlotSet k z K R h
          have hupd_eq : Function.update A₁ p₀.2 {z} = Function.update A₂ p₀.2 {z} := by
            funext i
            by_cases hij : i = p₀.2
            · subst hij; simp
            · simp [Function.update_of_ne hij, A₁, A₂, Finset.mem_erase, hij]
          have hA₁_j : A₁ p₀.2 = recSet k z K R 11 p₀.2 := if_pos hp₀_2U
          have hA₂_j : A₂ p₀.2 = recordSlotSet k z K R p₀.2 :=
            if_neg (Finset.notMem_erase p₀.2 U)
          have hstep :
              (∑ a ∈ Fintype.piFinset A₁,
                if ∀ p ∈ p₀ :: qs, corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
                then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
              (Cslot p₀.2 * pairEtaOf k) *
                (∑ a ∈ Fintype.piFinset A₂,
                  if ∀ p ∈ qs, corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
                  then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) := by
            rw [sum_piFinset_split_at z A₁ p₀.2, sum_piFinset_split_at z A₂ p₀.2,
              hupd_eq, hA₁_j, hA₂_j, Finset.mul_sum]
            refine Finset.sum_le_sum fun a₀ _ => ?_
            have hqs_indep : ∀ x : Reentry.Core k,
                (∀ p ∈ qs,
                  corePrefix4 k (Function.update a₀ p₀.2 x p.1) =
                    corePrefix4 k (Function.update a₀ p₀.2 x p.2)) ↔
                (∀ p ∈ qs, corePrefix4 k (a₀ p.1) = corePrefix4 k (a₀ p.2)) := by
              intro x
              refine forall₂_congr fun p hp => ?_
              have hne1 : p.1 ≠ p₀.2 := (Finset.mem_erase.mp (hall_qs p hp).2.1).1
              have hne2 : p.2 ≠ p₀.2 := (Finset.mem_erase.mp (hall_qs p hp).2.2).1
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            by_cases hP : ∀ p ∈ qs, corePrefix4 k (a₀ p.1) = corePrefix4 k (a₀ p.2)
            · let G (s : Site) : ℚ :=
                F (Function.update (Reentry.sitesOf (Reentry.routeOf k) a₀) p₀.2 s)
              have hLHS :
                  (∑ x ∈ recSet k z K R 11 p₀.2,
                    if ∀ p ∈ p₀ :: qs,
                      corePrefix4 k (Function.update a₀ p₀.2 x p.1) =
                        corePrefix4 k (Function.update a₀ p₀.2 x p.2)
                    then F (Reentry.sitesOf (Reentry.routeOf k) (Function.update a₀ p₀.2 x))
                    else 0) =
                  ∑ x ∈ (recSet k z K R 11 p₀.2).filter
                      (fun x => corePrefix4 k x = corePrefix4 k (a₀ p₀.1)),
                    G ((Reentry.routeOf k x).site 44) := by
                rw [sum_filter_eq_sum_ite]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hp₀_cond :
                    (∀ p ∈ p₀ :: qs,
                      corePrefix4 k (Function.update a₀ p₀.2 x p.1) =
                        corePrefix4 k (Function.update a₀ p₀.2 x p.2)) ↔
                    corePrefix4 k x = corePrefix4 k (a₀ p₀.1) := by
                  rw [List.forall_mem_cons, hqs_indep x, and_iff_left hP,
                    Function.update_of_ne hp₀_ne, Function.update_self, eq_comm]
                by_cases hx : corePrefix4 k x = corePrefix4 k (a₀ p₀.1)
                · rw [if_pos (hp₀_cond.mpr hx), if_pos hx, sitesOf_update]
                · rw [if_neg (mt hp₀_cond.mp hx), if_neg hx]
              have hRHS :
                  (∑ y ∈ recordSlotSet k z K R p₀.2,
                    if ∀ p ∈ qs,
                      corePrefix4 k (Function.update a₀ p₀.2 y p.1) =
                        corePrefix4 k (Function.update a₀ p₀.2 y p.2)
                    then F (Reentry.sitesOf (Reentry.routeOf k) (Function.update a₀ p₀.2 y))
                    else 0) =
                  ∑ y ∈ recordSlotSet k z K R p₀.2, G ((Reentry.routeOf k y).site 44) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [if_pos ((hqs_indep y).mpr hP), sitesOf_update]
              rw [hLHS, hRHS]
              exact slot_pinned_late_le k z K R hne hp₀_late (corePrefix4 k (a₀ p₀.1)) G
                (fun _ => hFl.nn _)
                (fun s h1 h2 => hFl.flat _ p₀.2 s h1 h2)
                (fun v hv => hFl.mono _ p₀.2 v hv)
            · have hLHS0 :
                  (∑ x ∈ recSet k z K R 11 p₀.2,
                    if ∀ p ∈ p₀ :: qs,
                      corePrefix4 k (Function.update a₀ p₀.2 x p.1) =
                        corePrefix4 k (Function.update a₀ p₀.2 x p.2)
                    then F (Reentry.sitesOf (Reentry.routeOf k) (Function.update a₀ p₀.2 x))
                    else 0) = 0 := by
                refine Finset.sum_eq_zero fun x _ => if_neg fun hc => hP ?_
                exact (hqs_indep x).mp fun p hp => hc p (List.mem_cons_of_mem _ hp)
              have hRHS0 :
                  (∑ y ∈ recordSlotSet k z K R p₀.2,
                    if ∀ p ∈ qs,
                      corePrefix4 k (Function.update a₀ p₀.2 y p.1) =
                        corePrefix4 k (Function.update a₀ p₀.2 y p.2)
                    then F (Reentry.sitesOf (Reentry.routeOf k) (Function.update a₀ p₀.2 y))
                    else 0) = 0 := by
                refine Finset.sum_eq_zero fun y _ => if_neg fun hc => hP ((hqs_indep y).mp hc)
              rw [hLHS0, hRHS0, mul_zero]
          have hih := ih (U.erase p₀.2) hnd_qs hall_qs
          have hprodU : Cslot p₀.2 * (∏ h ∈ U.erase p₀.2, Cslot h) = ∏ h ∈ U, Cslot h :=
            Finset.mul_prod_erase U Cslot hp₀_2U
          refine hstep.trans ?_
          have hmul := mul_le_mul_of_nonneg_left hih
            (mul_nonneg (hCslot_nn p₀.2) (pairEtaOf_nonneg k))
          refine hmul.trans (le_of_eq ?_)
          simp only [List.length_cons, pow_succ]
          calc (Cslot p₀.2 * pairEtaOf k) *
                (((∏ h ∈ U.erase p₀.2, Cslot h) * pairEtaOf k ^ qs.length) *
                  ∑ a' ∈ Fintype.piFinset (recordSlotSet k z K R),
                    F (Reentry.sitesOf (Reentry.routeOf k) a'))
              = ((Cslot p₀.2 * ∏ h ∈ U.erase p₀.2, Cslot h) *
                  (pairEtaOf k ^ qs.length * pairEtaOf k)) *
                  ∑ a' ∈ Fintype.piFinset (recordSlotSet k z K R),
                    F (Reentry.sitesOf (Reentry.routeOf k) a') := by ring
            _ = _ := by rw [hprodU]
    have hmain := hpeel_pairs ps Finset.univ hnodup
      (fun p hp => ⟨hlate p hp, Finset.mem_univ _, Finset.mem_univ _⟩)
    simp only [Finset.mem_univ, ite_true] at hmain
    have hCprod : (∏ h : Fin q, Cslot h) =
        ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
          recTotalPrice k K R * ((39 : ℚ) / 40) ^ quietSlotCount K R) *
        (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
          (witnessDen k (recordWitness k z K R) : ℚ)) := by
      dsimp only [Cslot]
      rw [Finset.prod_mul_distrib, prod_slotNumFactor_eq, inv_prod_slotRepDen_eq k z K R]
    rw [recordWitness_support]
    refine hmain.trans (le_of_eq ?_)
    rw [hCprod]
    try ring
  · -- Empty slot case: piFinset (recSet 11) = ∅, LHS = 0 ≤ RHS
    obtain ⟨h₀, hh₀⟩ := Classical.not_forall.mp hne
    rw [Finset.not_nonempty_iff_eq_empty] at hh₀
    have hemp : Fintype.piFinset (recSet k z K R 11) = ∅ := by
      ext a
      simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
      intro hall
      have := hall h₀
      rw [hh₀] at this
      exact Finset.notMem_empty _ this
    rw [hemp, Finset.sum_empty]
    have hrm_nn : 0 ≤ ∏ h : Fin q, Reentry.rootMass (Event.width k) K h :=
      Finset.prod_nonneg fun h _ => by unfold Reentry.rootMass; split_ifs <;> positivity
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hrm_nn (recTotalPrice_nonneg k K R)) (by positivity))
        (pow_nonneg (pairEtaOf_nonneg k) _))
      (mul_nonneg
        (div_nonneg (NNRat.coe_nonneg _) (NNRat.coe_nonneg _))
        (Finset.sum_nonneg fun _ _ => hFl.nn _))

/-! ### Section 3: Block-3 Seen Bound, `sortedMatchings`, and Tail Bound `T_b` -/

/-- Block-3 seen helper cap `s₃ = min(q, k₃ + x₃ + y₃ + h₃ + w₃ + t₃)`. -/
def seenAtThree {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) : ℕ :=
  let st₃ := statusToMix 3 (recStatus K R 3)
  let t₃ := (Finset.univ.filter fun h : Fin q =>
    (Reentry.Paired.ChainHistory.kind 3 (recStatus K R 3 h) = .free ∨
     Reentry.Paired.ChainHistory.kind 3 (recStatus K R 3 h) = .older) ∧
    R 3 h ≠ .dark).card
  min q (st₃.k + st₃.x + st₃.y + st₃.h + st₃.w + t₃)

/-- Early outside helpers activating in blocks `0..3`. -/
def earlyOutsideSlots {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) :
    Finset (Fin q) :=
  Finset.univ.filter fun h : Fin q =>
    h ∉ K ∧ ∃ b : Fin 11, b.val < 4 ∧ R b h ≠ .dark

private theorem kind_three_eq_free_iff (g : Reentry.Paired.Status) :
    Reentry.Paired.ChainHistory.kind 3 g = .free ↔ g = .pending := by
  cases g with
  | centered => simp [Reentry.Paired.ChainHistory.kind]
  | pending => simp [Reentry.Paired.ChainHistory.kind]
  | released a i rad mark =>
      simp only [Reentry.Paired.ChainHistory.kind, Reentry.Paired.ChainHistory.ageKind, iff_false]
      have hblk : 1 ≤ Reentry.Paired.DeltaReturn.blocks i rad := by
        unfold Reentry.Paired.DeltaReturn.blocks; split_ifs <;> omega
      split_ifs <;> first | decide | omega

/-- Section 3 seen inequality: `k₀ + e_early ≤ s₃`. -/
theorem earlyPlusRoot_le_seenAtThree {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) :
    K.card + (earlyOutsideSlots K R).card ≤ seenAtThree K R := by
  have hdisj_KE : Disjoint K (earlyOutsideSlots K R) :=
    Finset.disjoint_left.mpr fun h hk he => (mem_filter_iff.mp he).2.1 hk
  have hcard_union : (K ∪ earlyOutsideSlots K R).card = K.card + (earlyOutsideSlots K R).card :=
    Finset.card_union_of_disjoint hdisj_KE
  rw [← hcard_union]
  unfold seenAtThree
  refine le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q)) ?_
  let κ (h : Fin q) := Reentry.Paired.ChainHistory.kind 3 (recStatus K R 3 h)
  let nonFree : Finset (Fin q) := Finset.univ.filter fun h => κ h ≠ .free
  let actFree3 : Finset (Fin q) := Finset.univ.filter fun h =>
    (κ h = .free ∨ κ h = .older) ∧ R 3 h ≠ .dark
  have hst_sum :
      let st₃ := statusToMix 3 (recStatus K R 3)
      st₃.k + st₃.x + st₃.y + st₃.h + st₃.w = nonFree.card := by
    have htot := PhysicalRanks.population_total κ
    rw [Fintype.card_fin] at htot
    have hcomp : nonFree.card + Reentry.Paired.ChainHistory.population κ .free = q := by
      unfold Reentry.Paired.ChainHistory.population
      have hdisj_f : Disjoint nonFree (Finset.univ.filter fun h : Fin q => κ h = .free) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (mem_filter_iff.mp h1).2 (mem_filter_iff.mp h2).2
      have hunion_f : nonFree ∪ (Finset.univ.filter fun h : Fin q => κ h = .free) =
          Finset.univ := by
        ext h
        simp only [nonFree, Finset.mem_union, mem_filter_iff, Finset.mem_univ, true_and]
        exact iff_true_intro (Or.symm (Classical.em (κ h = .free)))
      have hcard_u := Finset.card_union_of_disjoint hdisj_f
      rw [hunion_f, Finset.card_univ, Fintype.card_fin] at hcard_u
      omega
    dsimp only [statusToMix, ChainDetailed.state, ChainCompact.End.asState]
    change Reentry.Paired.ChainHistory.population κ .center +
      Reentry.Paired.ChainHistory.population κ .one +
      Reentry.Paired.ChainHistory.population κ .two +
      Reentry.Paired.ChainHistory.population κ .fresh +
      Reentry.Paired.ChainHistory.population κ .older = nonFree.card
    omega
  try dsimp only at hst_sum ⊢
  rw [hst_sum]
  let freeAct3 : Finset (Fin q) := Finset.univ.filter fun h => κ h = .free ∧ R 3 h ≠ .dark
  have hdisj : Disjoint nonFree freeAct3 :=
    Finset.disjoint_left.mpr fun h h1 h2 => (mem_filter_iff.mp h1).2 (mem_filter_iff.mp h2).2.1
  have hsub_act : freeAct3 ⊆ actFree3 :=
    fun h hh => mem_filter_iff.mpr ⟨Finset.mem_univ h,
      Or.inl (mem_filter_iff.mp hh).2.1, (mem_filter_iff.mp hh).2.2⟩
  have hsub : K ∪ earlyOutsideSlots K R ⊆ nonFree ∪ freeAct3 := by
    intro h hh
    by_cases hnf : κ h ≠ .free
    · apply Finset.mem_union_left
      exact mem_filter_iff.mpr ⟨Finset.mem_univ h, hnf⟩
    · have hfr : κ h = .free := Classical.not_not.mp hnf
      have hpend : recStatus K R 3 h = .pending := (kind_three_eq_free_iff _).mp hfr
      obtain ⟨hnK, hdark3⟩ := (recStatus_eq_pending_iff K R h 3 (by norm_num)).mp hpend
      rcases Finset.mem_union.mp hh with hk | he
      · exact (hnK hk).elim
      · obtain ⟨_, _, b, hb4, hnd⟩ := mem_filter_iff.mp he
        by_cases hb3 : b.val < 3
        · exact (hnd (hdark3 b hb3)).elim
        · have hbeq : b = 3 := Fin.ext (by omega)
          rw [hbeq] at hnd
          apply Finset.mem_union_right
          exact mem_filter_iff.mpr ⟨Finset.mem_univ h, hfr, hnd⟩
  calc (K ∪ earlyOutsideSlots K R).card
      ≤ (nonFree ∪ freeAct3).card := Finset.card_le_card hsub
    _ = nonFree.card + freeAct3.card := Finset.card_union_of_disjoint hdisj
    _ ≤ nonFree.card + actFree3.card := Nat.add_le_add_left (Finset.card_le_card hsub_act) _

theorem tau4_le_half (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) :
    Reentry.tau4 k a ≤ q / 2 := by
  have h2 : 2 * Reentry.tau4 k a ≤ ∑ p : Reentry.Prefix4 k, Reentry.depth4Count k a p.1 p.2 := by
    unfold Reentry.tau4
    calc 2 * ((Finset.univ : Finset (Reentry.Prefix4 k)).filter
            fun p => 2 ≤ Reentry.depth4Count k a p.1 p.2).card
        = ∑ _p ∈ (Finset.univ : Finset (Reentry.Prefix4 k)).filter
            (fun p => 2 ≤ Reentry.depth4Count k a p.1 p.2), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Reentry.Prefix4 k)).filter
            (fun p => 2 ≤ Reentry.depth4Count k a p.1 p.2), Reentry.depth4Count k a p.1 p.2 :=
          Finset.sum_le_sum fun p hp => (mem_filter_iff.mp hp).2
      _ ≤ ∑ p : Reentry.Prefix4 k, Reentry.depth4Count k a p.1 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [sum_depth4Count_eq] at h2
  omega

/-- Remaining outside candidate set `M ⊆ Kᶜ` (`|M| ≤ q - 2`) from Section 3. -/
def candidateOutsideSlots {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) : Finset (Fin q) :=
  if 2 ≤ K.card then Kᶜ
  else if he : (earlyOutsideSlots K R).Nonempty then Kᶜ.erase (he.choose)
  else if hc : (Kᶜ).Nonempty then Kᶜ.erase (hc.choose)
  else ∅

theorem candidateOutsideSlots_card_le {q : ℕ} (hq2 : 2 ≤ q)
    {K : Finset (Fin q)} (hK1 : 1 ≤ K.card) (R : Fin 11 → Fin q → Reentry.Run) :
    (candidateOutsideSlots K R).card ≤ q - 2 := by
  have hKc : (Kᶜ).card = q - K.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  unfold candidateOutsideSlots
  by_cases hK2 : 2 ≤ K.card
  · rw [if_pos hK2, hKc]; omega
  · rw [if_neg hK2]
    have hKeq1 : K.card = 1 := by omega
    by_cases he : (earlyOutsideSlots K R).Nonempty
    · rw [dif_pos he]
      have hmem : he.choose ∈ Kᶜ :=
        Finset.mem_compl.mpr (mem_filter_iff.mp he.choose_spec).2.1
      rw [Finset.card_erase_of_mem hmem, hKc, hKeq1]
      omega
    · rw [dif_neg he]
      have hc : (Kᶜ).Nonempty := by
        rw [← Finset.card_pos, hKc, hKeq1]; omega
      rw [dif_pos hc, Finset.card_erase_of_mem hc.choose_spec, hKc, hKeq1]
      omega

/-- Number `D(a)` of depth-4 multiple groups within `candidateOutsideSlots K R` containing a late slot. -/
def lateMultiGroupCount (k : Fin 3) {q : ℕ}
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (a : Fin q → Reentry.Core k) : ℕ :=
  let M := candidateOutsideSlots K R
  ((Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
    2 ≤ (M.filter fun h => corePrefix4 k (a h) = p).card ∧
      ∃ h ∈ M, isLateSlot K R h ∧ corePrefix4 k (a h) = p).card

private theorem card_multiGroups_in_subset (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (S : Finset (Fin q)) :
    ((Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
      2 ≤ (S.filter fun h => corePrefix4 k (a h) = p).card).card ≤ S.card / 2 := by
  let Pset := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
    2 ≤ (S.filter fun h => corePrefix4 k (a h) = p).card
  have h2 : 2 * Pset.card ≤ S.card := by
    calc 2 * Pset.card
        = ∑ _p ∈ Pset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Pset, (S.filter fun h => corePrefix4 k (a h) = p).card :=
          Finset.sum_le_sum fun p hp => (mem_filter_iff.mp hp).2
      _ ≤ ∑ p : Reentry.Prefix4 k, (S.filter fun h => corePrefix4 k (a h) = p).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = S.card := by
          exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _) |>.symm
  show Pset.card ≤ S.card / 2
  omega

theorem depth4Count_eq_filter_card (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (p : Reentry.Prefix4 k) :
    Reentry.depth4Count k a p.1 p.2 =
      (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p).card :=
  (depth4Count_eq_sum k a p.1 p.2).trans
    ((Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl).trans
      card_filter_eq_sum_ite.symm)

/-- Section 3 group bound: `τ(a) ≤ min(⌊q/2⌋, max(1, ⌊s₃/2⌋) + D(a))` on `coreSetFiber k q z.1 K`. -/
theorem tau4_le_of_record (k : Fin 3) {q : ℕ} (hq2 : 2 ≤ q) (z : Reentry.Core k)
    {K : Finset (Fin q)} (hK1 : 1 ≤ K.card) (R : Fin 11 → Fin q → Reentry.Run)
    {a : Fin q → Reentry.Core k} (ha : a ∈ coreSetFiber k q z.1 K) :
    Reentry.tau4 k a ≤
      min (q / 2)
        (max 1 (seenAtThree K R / 2) + lateMultiGroupCount k K R a) := by
  refine le_min (tau4_le_half k a) ?_
  have haK : ∀ h : Fin q, (a h).1 = z.1 ↔ h ∈ K := by
    have hKeq := (mem_filter_iff.mp ha).2
    intro h
    rw [← hKeq]
    simp
  have hseen := earlyPlusRoot_le_seenAtThree K R
  let E := earlyOutsideSlots K R
  let M := candidateOutsideSlots K R
  let G_all := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
    2 ≤ Reentry.depth4Count k a p.1 p.2
  let G_late := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
    2 ≤ (M.filter fun h => corePrefix4 k (a h) = p).card ∧
      ∃ h ∈ M, isLateSlot K R h ∧ corePrefix4 k (a h) = p
  change G_all.card ≤ max 1 (seenAtThree K R / 2) + G_late.card
  have houtside_tri : ∀ h : Fin q, h ∉ K → h ∈ E ∨ isLateSlot K R h := by
    intro h hnK
    by_cases hex : ∃ b : Fin 11, b.val < 4 ∧ R b h ≠ .dark
    · exact Or.inl (mem_filter_iff.mpr ⟨Finset.mem_univ h, hnK, hex⟩)
    · refine Or.inr ⟨hnK, fun b hb => ?_⟩
      by_contra hnd
      exact hex ⟨b, hb, hnd⟩
  by_cases hK2 : 2 ≤ K.card
  · have hM_eq : M = Kᶜ := by unfold M candidateOutsideSlots; exact if_pos hK2
    let G_early := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
      2 ≤ ((K ∪ E).filter fun h => corePrefix4 k (a h) = p).card
    have hsub : G_all ⊆ G_early ∪ G_late := by
      intro p hp
      have hp2 : 2 ≤ (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p).card := by
        rw [← depth4Count_eq_filter_card]; exact (mem_filter_iff.mp hp).2
      by_cases hpz : p.1 = z.1
      · apply Finset.mem_union_left
        refine mem_filter_iff.mpr ⟨Finset.mem_univ p, hp2.trans (Finset.card_le_card ?_)⟩
        intro h hh
        have hcp := (mem_filter_iff.mp hh).2
        have haz : (a h).1 = z.1 := (congrArg Prod.fst hcp).trans hpz
        exact mem_filter_iff.mpr ⟨Finset.mem_union_left _ ((haK h).mp haz), hcp⟩
      · have hfib_Kc : (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p) =
            (M.filter fun h : Fin q => corePrefix4 k (a h) = p) := by
          rw [hM_eq]
          ext h
          simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_compl]
          refine ⟨fun hcp => ⟨fun hk => hpz ((congrArg Prod.fst hcp).symm.trans ((haK h).mpr hk)), hcp⟩,
            fun ⟨_, hcp⟩ => hcp⟩
        by_cases hhas_late : ∃ h ∈ M, isLateSlot K R h ∧ corePrefix4 k (a h) = p
        · apply Finset.mem_union_right
          refine mem_filter_iff.mpr ⟨Finset.mem_univ p, ?_, hhas_late⟩
          rwa [← hfib_Kc]
        · apply Finset.mem_union_left
          refine mem_filter_iff.mpr ⟨Finset.mem_univ p, hp2.trans (Finset.card_le_card ?_)⟩
          intro h hh
          have hh' := hh
          rw [hfib_Kc] at hh'
          have hM_mem : h ∈ M := (mem_filter_iff.mp hh').1
          have hcp : corePrefix4 k (a h) = p := (mem_filter_iff.mp hh).2
          have hnK : h ∉ K := Finset.mem_compl.mp (by rwa [← hM_eq])
          rcases houtside_tri h hnK with hE | hL
          · exact mem_filter_iff.mpr ⟨Finset.mem_union_right _ hE, hcp⟩
          · exact (hhas_late ⟨h, hM_mem, hL, hcp⟩).elim
    have hdisj_KE : Disjoint K E :=
      Finset.disjoint_left.mpr fun h hk he => (mem_filter_iff.mp he).2.1 hk
    have hce : G_early.card ≤ max 1 (seenAtThree K R / 2) := by
      have h1 := card_multiGroups_in_subset k a (K ∪ E)
      rw [Finset.card_union_of_disjoint hdisj_KE] at h1
      have hdiv : (K.card + E.card) / 2 ≤ seenAtThree K R / 2 := Nat.div_le_div_right hseen
      exact (h1.trans hdiv).trans (le_max_right 1 _)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hce _))
  · have hKeq1 : K.card = 1 := by omega
    have hno_root_multi : ∀ p : Reentry.Prefix4 k, p.1 = z.1 →
        ¬ (2 ≤ (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p).card) := by
      intro p hpz h2
      have hsubK : (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p) ⊆ K := by
        intro h hh
        have hcp := (mem_filter_iff.mp hh).2
        exact (haK h).mp ((congrArg Prod.fst hcp).trans hpz)
      have := h2.trans (Finset.card_le_card hsubK)
      omega
    by_cases he : E.Nonempty
    · let h_star := he.choose
      have hh_star_E : h_star ∈ E := he.choose_spec
      have hM_eq : M = Kᶜ.erase h_star := by
        unfold M candidateOutsideSlots
        rw [if_neg hK2, dif_pos he]
      let E' := E.erase h_star
      let G_early' := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
        2 ≤ (E'.filter fun h => corePrefix4 k (a h) = p).card
      have hsub : G_all ⊆ ({corePrefix4 k (a h_star)} ∪ G_early') ∪ G_late := by
        intro p hp
        have hp2 : 2 ≤ (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p).card := by
          rw [← depth4Count_eq_filter_card]; exact (mem_filter_iff.mp hp).2
        by_cases hps : p = corePrefix4 k (a h_star)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hps))
        · have hpz : p.1 ≠ z.1 := fun hz => hno_root_multi p hz hp2
          have hfib_M : (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p) =
              (M.filter fun h : Fin q => corePrefix4 k (a h) = p) := by
            rw [hM_eq]
            ext h
            simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_compl]
            refine ⟨fun hcp => ⟨⟨fun e => hps (e ▸ hcp.symm),
              fun hk => hpz ((congrArg Prod.fst hcp).symm.trans ((haK h).mpr hk))⟩, hcp⟩,
              fun ⟨_, hcp⟩ => hcp⟩
          by_cases hhas_late : ∃ h ∈ M, isLateSlot K R h ∧ corePrefix4 k (a h) = p
          · apply Finset.mem_union_right
            refine mem_filter_iff.mpr ⟨Finset.mem_univ p, ?_, hhas_late⟩
            rwa [← hfib_M]
          · apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine mem_filter_iff.mpr ⟨Finset.mem_univ p, hp2.trans (Finset.card_le_card ?_)⟩
            intro h hh
            have hh' := hh
            rw [hfib_M] at hh'
            have hM_mem : h ∈ M := (mem_filter_iff.mp hh').1
            have hM_er : h ∈ Kᶜ.erase h_star := by rwa [← hM_eq]
            have hcp : corePrefix4 k (a h) = p := (mem_filter_iff.mp hh).2
            have hne_star : h ≠ h_star := (Finset.mem_erase.mp hM_er).1
            have hnK : h ∉ K := Finset.mem_compl.mp (Finset.mem_erase.mp hM_er).2
            rcases houtside_tri h hnK with hE | hL
            · exact mem_filter_iff.mpr ⟨Finset.mem_erase.mpr ⟨hne_star, hE⟩, hcp⟩
            · exact (hhas_late ⟨h, hM_mem, hL, hcp⟩).elim
      have hce : ({corePrefix4 k (a h_star)} ∪ G_early').card ≤ max 1 (seenAtThree K R / 2) := by
        have h1 := card_multiGroups_in_subset k a E'
        have hE'_card : E'.card = E.card - 1 := Finset.card_erase_of_mem hh_star_E
        have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr he
        have harith : 1 + (E.card - 1) / 2 ≤ (K.card + E.card) / 2 := by omega
        have hdiv : (K.card + E.card) / 2 ≤ seenAtThree K R / 2 := Nat.div_le_div_right hseen
        calc ({corePrefix4 k (a h_star)} ∪ G_early').card
            ≤ ({corePrefix4 k (a h_star)} : Finset _).card + G_early'.card :=
              Finset.card_union_le _ _
          _ ≤ 1 + E'.card / 2 := by rw [Finset.card_singleton]; exact Nat.add_le_add_left h1 1
          _ = 1 + (E.card - 1) / 2 := by rw [hE'_card]
          _ ≤ max 1 (seenAtThree K R / 2) := (harith.trans hdiv).trans (le_max_right 1 _)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hce _))
    · have hE_emp : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      have hc : (Kᶜ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
      let h_star := hc.choose
      have hM_eq : M = Kᶜ.erase h_star := by
        unfold M candidateOutsideSlots
        rw [if_neg hK2, dif_neg he, dif_pos hc]
      have hsub : G_all ⊆ {corePrefix4 k (a h_star)} ∪ G_late := by
        intro p hp
        have hp2 : 2 ≤ (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p).card := by
          rw [← depth4Count_eq_filter_card]; exact (mem_filter_iff.mp hp).2
        by_cases hps : p = corePrefix4 k (a h_star)
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hps)
        · have hpz : p.1 ≠ z.1 := fun hz => hno_root_multi p hz hp2
          have hfib_M : (Finset.univ.filter fun h : Fin q => corePrefix4 k (a h) = p) =
              (M.filter fun h : Fin q => corePrefix4 k (a h) = p) := by
            rw [hM_eq]
            ext h
            simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_compl]
            refine ⟨fun hcp => ⟨⟨fun e => hps (e ▸ hcp.symm),
              fun hk => hpz ((congrArg Prod.fst hcp).symm.trans ((haK h).mpr hk))⟩, hcp⟩,
              fun ⟨_, hcp⟩ => hcp⟩
          apply Finset.mem_union_right
          have hMfib_ne : (M.filter fun h : Fin q => corePrefix4 k (a h) = p).Nonempty := by
            rw [← Finset.card_pos, ← hfib_M]; omega
          obtain ⟨h₀, hh₀⟩ := hMfib_ne
          obtain ⟨hh₀_M, hh₀_cp⟩ := mem_filter_iff.mp hh₀
          have hh₀_er : h₀ ∈ Kᶜ.erase h_star := by rwa [← hM_eq]
          have hh₀_nK : h₀ ∉ K := Finset.mem_compl.mp (Finset.mem_erase.mp hh₀_er).2
          have hh₀_late : isLateSlot K R h₀ := by
            rcases houtside_tri h₀ hh₀_nK with hE | hL
            · rw [hE_emp] at hE; exact (Finset.notMem_empty h₀ hE).elim
            · exact hL
          refine mem_filter_iff.mpr ⟨Finset.mem_univ p, ?_, ⟨h₀, hh₀_M, hh₀_late, hh₀_cp⟩⟩
          rwa [← hfib_M]
      calc G_all.card
          ≤ ({corePrefix4 k (a h_star)} ∪ G_late).card := Finset.card_le_card hsub
        _ ≤ ({corePrefix4 k (a h_star)} : Finset _).card + G_late.card :=
            Finset.card_union_le _ _
        _ ≤ max 1 (seenAtThree K R / 2) + G_late.card := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right (le_max_left 1 _) _

private theorem list_map_const_sum_nat {α : Type} (c : ℕ) :
    ∀ (l : List α), (l.map fun _ => c).sum = l.length * c
  | [] => by simp
  | _ :: tl => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, list_map_const_sum_nat c tl]
      ring

private theorem list_map_const_sum_rat {α : Type} (c : ℚ) :
    ∀ (l : List α), (l.map fun _ => c).sum = (l.length : ℚ) * c
  | [] => by simp
  | _ :: tl => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        list_map_const_sum_rat c tl]
      ring

private theorem list_sum_map_mul_right_nat {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ (l : List α), (l.map fun x => f x * c).sum = (l.map f).sum * c
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_mul_right_nat f c xs, Nat.add_mul]

private theorem list_single_le_sum_rat :
    ∀ {l : List ℚ}, (∀ x ∈ l, 0 ≤ x) → ∀ {a : ℚ}, a ∈ l → a ≤ l.sum
  | [], _, _, ha => (List.not_mem_nil ha).elim
  | hd :: tl, hnn, a, ha => by
      simp only [List.mem_cons] at ha
      simp only [List.sum_cons]
      rcases ha with rfl | htl
      · have htl_nn : 0 ≤ tl.sum :=
          List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem _ hx)
        linarith
      · have hhd_nn : 0 ≤ hd := hnn hd (List.mem_cons_self ..)
        have hih := list_single_le_sum_rat
          (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) htl
        linarith

private theorem list_mem_of_mem_erase {α : Type} [DecidableEq α] {y z : α} :
    ∀ {l : List α}, z ∈ l.erase y → z ∈ l
  | [], h => h
  | x :: xs, h => by
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head] at h
        exact List.mem_cons_of_mem _ h
      · rw [List.erase_cons_tail (by simp [Ne.symm hyx])] at h
        rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (list_mem_of_mem_erase hxs)

private theorem list_mem_erase_of_ne {α : Type} [DecidableEq α] {z y : α} (hne : z ≠ y) :
    ∀ {l : List α}, z ∈ l → z ∈ l.erase y
  | [], hz => hz
  | x :: xs, hz => by
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head]
        exact (List.mem_cons.mp hz).resolve_left hne
      · rw [List.erase_cons_tail (by simp [Ne.symm hyx])]
        rcases List.mem_cons.mp hz with rfl | hxs
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (list_mem_erase_of_ne hne hxs)

private theorem list_not_mem_erase {α : Type} [DecidableEq α] {y : α} :
    ∀ {l : List α}, l.Nodup → y ∉ l.erase y
  | [], _, h => List.not_mem_nil h
  | x :: xs, hnd, h => by
      obtain ⟨hx_nmem, hnd_xs⟩ := List.nodup_cons.mp hnd
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head] at h
        exact hx_nmem h
      · rw [List.erase_cons_tail (by simp [Ne.symm hyx])] at h
        rcases List.mem_cons.mp h with rfl | hxs
        · exact hyx rfl
        · exact list_not_mem_erase hnd_xs hxs

private theorem list_nodup_erase {α : Type} [DecidableEq α] (y : α) :
    ∀ {l : List α}, l.Nodup → (l.erase y).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      obtain ⟨hx_nmem, hnd_xs⟩ := List.nodup_cons.mp hnd
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head]
        exact hnd_xs
      · rw [List.erase_cons_tail (by simp [Ne.symm hyx])]
        exact List.nodup_cons.mpr
          ⟨fun hm => hx_nmem (list_mem_of_mem_erase hm), list_nodup_erase y hnd_xs⟩

private theorem list_length_erase_of_mem {α : Type} [DecidableEq α] {y : α} :
    ∀ {l : List α}, y ∈ l → (l.erase y).length + 1 = l.length
  | [], hy => (List.not_mem_nil hy).elim
  | x :: xs, hy => by
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head]
        try rfl
      · have hy_xs : y ∈ xs := (List.mem_cons.mp hy).resolve_left hyx
        rw [List.erase_cons_tail (by simp [Ne.symm hyx]),
          List.length_cons, List.length_cons, ← list_length_erase_of_mem hy_xs]

private theorem list_length_erase_le {α : Type} [DecidableEq α] (y : α) :
    ∀ (l : List α), (l.erase y).length ≤ l.length
  | [] => le_rfl
  | x :: xs => by
      by_cases hyx : y = x
      · subst hyx
        rw [List.erase_cons_head, List.length_cons]
        exact Nat.le_succ _
      · rw [List.erase_cons_tail (by simp [Ne.symm hyx]), List.length_cons, List.length_cons]
        exact Nat.succ_le_succ (list_length_erase_le y xs)

private theorem sortedMatchings_length {α : Type} [DecidableEq α] :
    ∀ (b : ℕ) (L : List α), L.Nodup →
      (sortedMatchings b L).length * (2 ^ b * Nat.factorial b) =
        Nat.descFactorial L.length (2 * b)
  | 0, _, _ => by simp [sortedMatchings]
  | b + 1, [], _ => by
      rw [Nat.descFactorial_of_lt (by simp only [List.length_nil]; omega)]
      simp [sortedMatchings]
  | b + 1, _ :: xs, hnd => by
      obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [sortedMatchings, List.length_append, List.length_flatMap, List.length_map,
        List.length_cons]
      rw [Nat.add_mul, sortedMatchings_length (b + 1) xs hnd_xs]
      have hfactor : 2 ^ (b + 1) * Nat.factorial (b + 1) =
          (2 * b + 2) * (2 ^ b * Nat.factorial b) := by
        rw [Nat.pow_succ, Nat.factorial_succ]
        try ring
      have hmap_sum :
          ((xs.map fun y => (sortedMatchings b (xs.erase y)).length).sum) *
            (2 ^ (b + 1) * Nat.factorial (b + 1)) =
          xs.length * (2 * b + 2) * Nat.descFactorial (xs.length - 1) (2 * b) := by
        rcases xs with _ | ⟨z, zs⟩
        · simp
        · let m := zs.length
          have hconst : ∀ y ∈ z :: zs,
              (sortedMatchings b ((z :: zs).erase y)).length * (2 ^ b * Nat.factorial b) =
                Nat.descFactorial m (2 * b) := by
            intro y hy
            rw [sortedMatchings_length b _ (list_nodup_erase y hnd_xs)]
            have hlen : ((z :: zs).erase y).length = m := by
              have h1 := list_length_erase_of_mem hy
              simp only [List.length_cons] at h1
              dsimp only [m]
              omega
            rw [hlen]
          rw [hfactor]
          calc ((List.map (fun y => (sortedMatchings b ((z :: zs).erase y)).length) (z :: zs)).sum) *
                ((2 * b + 2) * (2 ^ b * Nat.factorial b))
              = (2 * b + 2) *
                  (((z :: zs).map fun y =>
                    (sortedMatchings b ((z :: zs).erase y)).length *
                      (2 ^ b * Nat.factorial b)).sum) := by
                rw [list_sum_map_mul_right_nat]
                try ring
            _ = (2 * b + 2) *
                  (((z :: zs).map fun _ => Nat.descFactorial m (2 * b)).sum) := by
                congr 2
                exact List.map_congr_left hconst
            _ = (z :: zs).length * (2 * b + 2) * Nat.descFactorial m (2 * b) := by
                rw [list_map_const_sum_nat]
                try ring
      rw [hmap_sum]
      rcases xs with _ | ⟨z, zs⟩
      · simp [Nat.descFactorial_of_lt (show 0 < 2 * (b + 1) by omega),
          Nat.descFactorial_of_lt (show 1 < 2 * (b + 1) by omega)]
      · let m := zs.length
        change Nat.descFactorial (m + 1) (2 * (b + 1)) +
            (m + 1) * (2 * b + 2) * Nat.descFactorial m (2 * b) =
          Nat.descFactorial (m + 2) (2 * (b + 1))
        have hexp : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
        rw [hexp,
          Nat.succ_descFactorial_succ m (2 * b + 1),
          Nat.descFactorial_succ m (2 * b),
          Nat.succ_descFactorial_succ (m + 1) (2 * b + 1),
          Nat.succ_descFactorial_succ m (2 * b)]
        by_cases hlt : m < 2 * b
        · rw [Nat.descFactorial_of_lt hlt]
          simp
        · have hge : 2 * b ≤ m := by omega
          have hadd : (m - 2 * b) + (2 * b + 2) = m + 2 := by omega
          calc (m + 1) * ((m - 2 * b) * m.descFactorial (2 * b)) +
                (m + 1) * (2 * b + 2) * m.descFactorial (2 * b)
              = ((m - 2 * b) + (2 * b + 2)) * ((m + 1) * m.descFactorial (2 * b)) := by ring
            _ = (m + 2) * ((m + 1) * m.descFactorial (2 * b)) := by rw [hadd]

private theorem sortedMatchings_sound {α : Type} [DecidableEq α] :
    ∀ (b : ℕ) (L : List α), L.Nodup →
      ∀ ps ∈ sortedMatchings b L,
        ps.length = b ∧
          (ps.flatMap fun p => [p.1, p.2]).Nodup ∧
          (∀ p ∈ ps, p.1 ∈ L ∧ p.2 ∈ L)
  | 0, _, _, ps, hps => by
      simp only [sortedMatchings, List.mem_singleton] at hps
      subst hps
      exact ⟨rfl, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | _ + 1, [], _, _, hps => by simp [sortedMatchings] at hps
  | b + 1, x :: xs, hnd, ps, hps => by
      obtain ⟨hx_nmem, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [sortedMatchings, List.mem_append, List.mem_flatMap, List.mem_map] at hps
      rcases hps with hrest | ⟨y, hy_xs, ps', hps', rfl⟩
      · obtain ⟨hlen, hnd_p, hmem_p⟩ := sortedMatchings_sound (b + 1) xs hnd_xs ps hrest
        exact ⟨hlen, hnd_p, fun p hp =>
          ⟨List.mem_cons_of_mem x (hmem_p p hp).1, List.mem_cons_of_mem x (hmem_p p hp).2⟩⟩
      · obtain ⟨hlen', hnd_p', hmem_p'⟩ :=
          sortedMatchings_sound b (xs.erase y) (list_nodup_erase y hnd_xs) ps' hps'
        have hxy : x ≠ y := fun e => hx_nmem (e ▸ hy_xs)
        have hno_xy : ∀ z' ∈ (ps'.flatMap fun p => [p.1, p.2]), z' ≠ x ∧ z' ≠ y := by
          intro z' hz'
          obtain ⟨p, hp, hpz⟩ := List.mem_flatMap.mp hz'
          have hmem_er : z' ∈ xs.erase y := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
            rcases hpz with rfl | rfl
            · exact (hmem_p' p hp).1
            · exact (hmem_p' p hp).2
          have hy_nmem : y ∉ xs.erase y := list_not_mem_erase hnd_xs
          exact ⟨fun e => hx_nmem (e ▸ list_mem_of_mem_erase hmem_er),
            fun e => hy_nmem (e ▸ hmem_er)⟩
        refine ⟨by simp [hlen'], ?_, ?_⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, ?_, hnd_p'⟩
          · simp only [List.mem_cons]
            rintro (rfl | hmem)
            · exact hxy rfl
            · exact (hno_xy x hmem).1 rfl
          · exact fun hmem => (hno_xy y hmem).2 rfl
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem x hy_xs⟩
          · exact ⟨List.mem_cons_of_mem x (list_mem_of_mem_erase (hmem_p' p hp').1),
              List.mem_cons_of_mem x (list_mem_of_mem_erase (hmem_p' p hp').2)⟩

private theorem nodup_move_pair_front {α : Type} (l₁ l₂ : List α) (a b : α)
    (h : (l₁ ++ a :: b :: l₂).Nodup) :
    (a :: b :: (l₁ ++ l₂)).Nodup := by
  have hperm : (a :: b :: (l₁ ++ l₂)).Perm (l₁ ++ a :: b :: l₂) := by
    have hp : ([a, b] ++ l₁ ++ l₂).Perm (l₁ ++ [a, b] ++ l₂) :=
      List.perm_append_comm.append_right l₂
    simpa using hp
  exact hperm.nodup_iff.mpr h

private theorem sortedMatchings_complete_aux {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (L : List α), L.length = n → L.Nodup →
      ∀ (qs : List (α × α)),
        (qs.flatMap fun p => [p.1, p.2]).Nodup →
        (∀ p ∈ qs, p.1 ∈ L ∧ p.2 ∈ L) →
        ∃ ps ∈ sortedMatchings qs.length L,
          ∀ p ∈ ps, (p ∈ qs ∨ (p.2, p.1) ∈ qs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro L hLn hnd qs hnd_q hmem
      cases L with
      | nil =>
          cases qs with
          | nil =>
              exact ⟨[], by simp [sortedMatchings], fun _ h => (List.not_mem_nil h).elim⟩
          | cons q₀ _ =>
              exact (List.not_mem_nil (hmem q₀ (List.mem_cons_self ..)).1).elim
      | cons x xs =>
          obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
          by_cases hx_used : x ∈ (qs.flatMap fun p => [p.1, p.2])
          · obtain ⟨q₀, hq₀_mem, hq₀_x⟩ := List.mem_flatMap.mp hx_used
            obtain ⟨qs₁, qs₂, rfl⟩ := List.append_of_mem hq₀_mem
            let qs' := qs₁ ++ qs₂
            have hlen_eq : (qs₁ ++ q₀ :: qs₂).length = qs'.length + 1 := by
              dsimp only [qs']
              rw [List.length_append, List.length_append, List.length_cons]
              omega
            have hflat_split :
                ((qs₁ ++ q₀ :: qs₂).flatMap fun p => [p.1, p.2]) =
                  (qs₁.flatMap fun p => [p.1, p.2]) ++
                    (q₀.1 :: q₀.2 :: (qs₂.flatMap fun p => [p.1, p.2])) := by
              simp [List.flatMap_append]
            rw [hflat_split] at hnd_q
            have hnd_rot :
                (q₀.1 :: q₀.2 :: (qs'.flatMap fun p => [p.1, p.2])).Nodup := by
              dsimp only [qs']
              rw [List.flatMap_append]
              exact nodup_move_pair_front _ _ q₀.1 q₀.2 hnd_q
            simp only [List.nodup_cons, List.mem_cons] at hnd_rot
            have hq0_ne : q₀.1 ≠ q₀.2 := fun e => hnd_rot.1 (Or.inl e)
            have hq01_nmem : q₀.1 ∉ (qs'.flatMap fun p => [p.1, p.2]) :=
              fun hm => hnd_rot.1 (Or.inr hm)
            have hq02_nmem : q₀.2 ∉ (qs'.flatMap fun p => [p.1, p.2]) := hnd_rot.2.1
            have hnd_qs' : (qs'.flatMap fun p => [p.1, p.2]).Nodup := hnd_rot.2.2
            let y : α := if q₀.1 = x then q₀.2 else q₀.1
            have hq₀_cases : q₀ = (x, y) ∨ q₀ = (y, x) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀_x
              rcases hq₀_x with h1 | h2
              · left
                apply Prod.ext
                · exact h1.symm
                · dsimp only [y]; rw [if_pos h1.symm]
              · right
                apply Prod.ext
                · dsimp only [y]; rw [if_neg (fun e => hq0_ne (e.trans h2))]
                · exact h2.symm
            have hy_ne_x : y ≠ x := by
              rcases hq₀_cases with h | h
              · intro e
                exact hq0_ne ((congrArg Prod.fst h).trans
                  (e.symm.trans (congrArg Prod.snd h).symm))
              · intro e
                exact hq0_ne ((congrArg Prod.fst h).trans
                  (e.trans (congrArg Prod.snd h).symm))
            have hy_xs : y ∈ xs := by
              have hq₀_in := hmem q₀ (by simp)
              have hy_L : y ∈ x :: xs := by
                rcases hq₀_cases with h | h
                · rw [h] at hq₀_in; exact hq₀_in.2
                · rw [h] at hq₀_in; exact hq₀_in.1
              exact (List.mem_cons.mp hy_L).resolve_left hy_ne_x
            have hmem_qs' : ∀ p ∈ qs', p.1 ∈ xs.erase y ∧ p.2 ∈ xs.erase y := by
              intro p hp
              have hp_in : p ∈ qs₁ ++ q₀ :: qs₂ := by
                dsimp only [qs'] at hp
                rcases List.mem_append.mp hp with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              have hpL := hmem p hp_in
              have hp1_flat : p.1 ∈ (qs'.flatMap fun r => [r.1, r.2]) :=
                List.mem_flatMap.mpr ⟨p, hp, by simp⟩
              have hp2_flat : p.2 ∈ (qs'.flatMap fun r => [r.1, r.2]) :=
                List.mem_flatMap.mpr ⟨p, hp, by simp⟩
              have hnot_xy : ∀ z' ∈ (qs'.flatMap fun r => [r.1, r.2]), z' ≠ x ∧ z' ≠ y := by
                intro z' hz'
                rcases hq₀_cases with h | h
                · have h1 := congrArg Prod.fst h
                  have h2 := congrArg Prod.snd h
                  exact ⟨fun e => hq01_nmem (by rw [h1, ← e]; exact hz'),
                    fun e => hq02_nmem (by rw [h2, ← e]; exact hz')⟩
                · have h1 := congrArg Prod.fst h
                  have h2 := congrArg Prod.snd h
                  exact ⟨fun e => hq02_nmem (by rw [h2, ← e]; exact hz'),
                    fun e => hq01_nmem (by rw [h1, ← e]; exact hz')⟩
              have hp1_xs : p.1 ∈ xs :=
                (List.mem_cons.mp hpL.1).resolve_left (hnot_xy p.1 hp1_flat).1
              have hp2_xs : p.2 ∈ xs :=
                (List.mem_cons.mp hpL.2).resolve_left (hnot_xy p.2 hp2_flat).1
              exact ⟨list_mem_erase_of_ne (hnot_xy p.1 hp1_flat).2 hp1_xs,
                list_mem_erase_of_ne (hnot_xy p.2 hp2_flat).2 hp2_xs⟩
            have hlt_er : (xs.erase y).length < n := by
              have hle := list_length_erase_le y xs
              simp only [List.length_cons] at hLn
              omega
            obtain ⟨ps', hps'_mem, hps'_sub⟩ :=
              ih (xs.erase y).length hlt_er (xs.erase y) rfl (list_nodup_erase y hnd_xs) qs' hnd_qs' hmem_qs'
            refine ⟨(x, y) :: ps', ?_, ?_⟩
            · rw [hlen_eq]
              simp only [sortedMatchings, List.mem_append, List.mem_flatMap, List.mem_map]
              exact Or.inr ⟨y, hy_xs, ps', hps'_mem, rfl⟩
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · rcases hq₀_cases with h | h
                · left; rw [← h]; simp
                · right; try dsimp only; rw [← h]; simp
              · have hsub_in : ∀ r ∈ qs', r ∈ qs₁ ++ q₀ :: qs₂ := by
                  intro r hr
                  dsimp only [qs'] at hr
                  rcases List.mem_append.mp hr with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                rcases hps'_sub p hp' with h1 | h2
                · exact Or.inl (hsub_in p h1)
                · exact Or.inr (hsub_in (p.2, p.1) h2)
          · have hmem_xs : ∀ p ∈ qs, p.1 ∈ xs ∧ p.2 ∈ xs := by
              intro p hp
              have hpL := hmem p hp
              have hne1 : p.1 ≠ x := fun e =>
                hx_used (List.mem_flatMap.mpr ⟨p, hp, by simp [e]⟩)
              have hne2 : p.2 ≠ x := fun e =>
                hx_used (List.mem_flatMap.mpr ⟨p, hp, by simp [e]⟩)
              exact ⟨(List.mem_cons.mp hpL.1).resolve_left hne1,
                (List.mem_cons.mp hpL.2).resolve_left hne2⟩
            have hlt_xs : xs.length < n := by
              simp only [List.length_cons] at hLn; omega
            obtain ⟨ps, hps_mem, hps_sub⟩ :=
              ih xs.length hlt_xs xs rfl hnd_xs qs hnd_q hmem_xs
            refine ⟨ps, ?_, hps_sub⟩
            cases hqlen : qs.length with
            | zero =>
                rw [hqlen] at hps_mem
                simp only [sortedMatchings] at hps_mem ⊢
                exact hps_mem
            | succ b' =>
                rw [hqlen] at hps_mem
                simp only [sortedMatchings, List.mem_append]
                exact Or.inl hps_mem

private theorem descFactorial_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ∀ d : ℕ, Nat.descFactorial m₁ d ≤ Nat.descFactorial m₂ d
  | 0 => le_rfl
  | d + 1 => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right h d) (descFactorial_mono_left h d)

/-- Oriented `b`-matchings of `candidateOutsideSlots K R` whose second coordinates are late. -/
private def lateMatchingsList {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (b : ℕ) : List (List (Fin q × Fin q)) :=
  ((sortedMatchings b (candidateOutsideSlots K R).toList).filter fun ps =>
    ps.all fun p => decide (isLateSlot K R p.1 ∨ isLateSlot K R p.2)).map fun ps =>
      ps.map fun p => if isLateSlot K R p.2 then p else (p.2, p.1)

private theorem nodup_orient_pairs {α : Type} (sw : α × α → Bool) :
    ∀ (ps : List (α × α)),
      (ps.flatMap fun p => [p.1, p.2]).Nodup →
      (((ps.map fun p => if sw p then p else (p.2, p.1)).flatMap
        fun p => [p.1, p.2])).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hnd => by
      simp only [List.flatMap_cons, List.map_cons] at hnd ⊢
      have hperm_tail :
          (((ps.map fun q' => if sw q' then q' else (q'.2, q'.1)).flatMap
            fun q' => [q'.1, q'.2])).Perm
          (ps.flatMap fun q' => [q'.1, q'.2]) := by
        clear hnd
        induction ps with
        | nil => exact List.Perm.nil
        | cons r rs ihr =>
            simp only [List.map_cons, List.flatMap_cons]
            refine List.Perm.append ?_ ihr
            by_cases hs : sw r
            · rw [if_pos hs]
            · rw [if_neg hs]
              exact List.Perm.swap r.1 r.2 []
      have hperm_head :
          ([if sw p then p else (p.2, p.1)].flatMap fun q' => [q'.1, q'.2]).Perm
            [p.1, p.2] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hs : sw p
        · rw [if_pos hs]
        · rw [if_neg hs]
          exact List.Perm.swap p.1 p.2 []
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hperm_head
      exact (hperm_head.append hperm_tail).nodup_iff.mpr hnd

private theorem lateMatchingsList_props {q : ℕ} (hq2 : 2 ≤ q)
    {K : Finset (Fin q)} (hK1 : 1 ≤ K.card) (R : Fin 11 → Fin q → Reentry.Run) (b : ℕ) :
    (lateMatchingsList K R b).length * (2 ^ b * Nat.factorial b) ≤
      Nat.descFactorial (q - 2) (2 * b) ∧
    (∀ ps' ∈ lateMatchingsList K R b,
      ps'.length = b ∧
      (ps'.flatMap fun p => [p.1, p.2]).Nodup ∧
      (∀ p ∈ ps', isLateSlot K R p.2)) := by
  let M := candidateOutsideSlots K R
  have hM_nd : M.toList.Nodup := Finset.nodup_toList M
  have hM_len : M.toList.length ≤ q - 2 := by
    rw [Finset.length_toList]
    exact candidateOutsideSlots_card_le hq2 hK1 R
  refine ⟨?_, ?_⟩
  · unfold lateMatchingsList
    rw [List.length_map]
    calc _ ≤ (sortedMatchings b M.toList).length * (2 ^ b * Nat.factorial b) :=
          Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ = Nat.descFactorial M.toList.length (2 * b) :=
          sortedMatchings_length b M.toList hM_nd
      _ ≤ Nat.descFactorial (q - 2) (2 * b) :=
          descFactorial_mono_left hM_len (2 * b)
  · intro ps' hps'
    unfold lateMatchingsList at hps'
    obtain ⟨ps, hps_filt, rfl⟩ := List.mem_map.mp hps'
    obtain ⟨hps_mem, hps_all⟩ := List.mem_filter.mp hps_filt
    obtain ⟨hlen, hnd_ps, _⟩ := sortedMatchings_sound b M.toList hM_nd ps hps_mem
    have hnd_or : ((ps.map fun p => if isLateSlot K R p.2 then p else (p.2, p.1)).flatMap
        fun p => [p.1, p.2]).Nodup := by
      have e : (ps.map fun p => if isLateSlot K R p.2 then p else (p.2, p.1)) =
          (ps.map fun p => if decide (isLateSlot K R p.2) = true then p else (p.2, p.1)) := by
        congr 1
        funext p
        by_cases hl : isLateSlot K R p.2 <;> simp [hl]
      rw [e]
      exact nodup_orient_pairs (fun p => decide (isLateSlot K R p.2)) ps hnd_ps
    refine ⟨by rw [List.length_map, hlen], hnd_or, ?_⟩
    intro p' hp'
    obtain ⟨p, hp_in, rfl⟩ := List.mem_map.mp hp'
    have hor : isLateSlot K R p.1 ∨ isLateSlot K R p.2 :=
      of_decide_eq_true (List.all_eq_true.mp hps_all p hp_in)
    by_cases hl2 : isLateSlot K R p.2
    · rw [if_pos hl2]; exact hl2
    · rw [if_neg hl2]; exact hor.resolve_right hl2

private theorem exists_lateMatching_of_le (k : Fin 3) {q : ℕ}
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (a : Fin q → Reentry.Core k) {b : ℕ} (hb : b ≤ lateMultiGroupCount k K R a) :
    ∃ ps' ∈ lateMatchingsList K R b,
      ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2) := by
  let M := candidateOutsideSlots K R
  let G_late := (Finset.univ : Finset (Reentry.Prefix4 k)).filter fun p =>
    2 ≤ (M.filter fun h => corePrefix4 k (a h) = p).card ∧
      ∃ h ∈ M, isLateSlot K R h ∧ corePrefix4 k (a h) = p
  obtain ⟨Psub, hPsub_le, hPsub_card⟩ := Finset.exists_subset_card_eq hb
  have hpick : ∀ p ∈ Psub,
      ∃ pr : Fin q × Fin q,
        pr.1 ∈ M ∧ pr.2 ∈ M ∧ pr.1 ≠ pr.2 ∧ isLateSlot K R pr.2 ∧
          corePrefix4 k (a pr.1) = p ∧ corePrefix4 k (a pr.2) = p := by
    intro p hp
    obtain ⟨_, hcard2, h₂, hh₂_M, hh₂_late, hh₂_cp⟩ := mem_filter_iff.mp (hPsub_le hp)
    have hh₂_fib : h₂ ∈ M.filter (fun h => corePrefix4 k (a h) = p) :=
      mem_filter_iff.mpr ⟨hh₂_M, hh₂_cp⟩
    have her_ne : ((M.filter fun h => corePrefix4 k (a h) = p).erase h₂).Nonempty := by
      have hcard2' : 2 ≤ (M.filter fun h => corePrefix4 k (a h) = p).card := hcard2
      rw [← Finset.card_pos, Finset.card_erase_of_mem hh₂_fib]; omega
    obtain ⟨h₁, hh₁_er⟩ := her_ne
    obtain ⟨hh₁_ne, hh₁_fib⟩ := Finset.mem_erase.mp hh₁_er
    obtain ⟨hh₁_M, hh₁_cp⟩ := mem_filter_iff.mp hh₁_fib
    exact ⟨(h₁, h₂), hh₁_M, hh₂_M, hh₁_ne, hh₂_late, hh₁_cp, hh₂_cp⟩
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · subst hq0
    have hcnt0 : lateMultiGroupCount k K R a = 0 := by
      unfold lateMultiGroupCount
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
      obtain ⟨_, _, h, _⟩ := mem_filter_iff.mp hp
      exact h.elim0
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨[], by simp [lateMatchingsList, sortedMatchings], by simp⟩
  let pickPr (p : Reentry.Prefix4 k) : Fin q × Fin q :=
    if hp : p ∈ Psub then (hpick p hp).choose else (⟨0, hq_pos⟩, ⟨0, hq_pos⟩)
  have hpick_spec : ∀ p (hp : p ∈ Psub),
      (pickPr p).1 ∈ M ∧ (pickPr p).2 ∈ M ∧ (pickPr p).1 ≠ (pickPr p).2 ∧
        isLateSlot K R (pickPr p).2 ∧
        corePrefix4 k (a (pickPr p).1) = p ∧ corePrefix4 k (a (pickPr p).2) = p := by
    intro p hp
    dsimp only [pickPr]
    rw [dif_pos hp]
    exact (hpick p hp).choose_spec
  let qs : List (Fin q × Fin q) := Psub.toList.map pickPr
  have hqs_len : qs.length = b := by
    dsimp only [qs]
    rw [List.length_map, Finset.length_toList, hPsub_card]
  have hqs_nd : (qs.flatMap fun pr => [pr.1, pr.2]).Nodup := by
    have haux : ∀ (ps_p : List (Reentry.Prefix4 k)),
        ps_p.Nodup → (∀ p ∈ ps_p, p ∈ Psub) →
        (((ps_p.map pickPr).flatMap fun pr => [pr.1, pr.2])).Nodup := by
      intro ps_p
      induction ps_p with
      | nil => intro _ _; exact List.nodup_nil
      | cons p ps_p ih =>
          intro hnd_p hsub_p
          obtain ⟨hp_nmem, hnd_rest⟩ := List.nodup_cons.mp hnd_p
          have hp_P : p ∈ Psub := hsub_p p (List.mem_cons_self ..)
          have hrest_P : ∀ r ∈ ps_p, r ∈ Psub :=
            fun r hr => hsub_p r (List.mem_cons_of_mem _ hr)
          obtain ⟨_, _, h12_ne, _, hcp1, hcp2⟩ := hpick_spec p hp_P
          simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons]
          have hdisj_rest : ∀ z' ∈ ((ps_p.map pickPr).flatMap fun pr => [pr.1, pr.2]),
              corePrefix4 k (a z') ≠ p := by
            intro z' hz'
            obtain ⟨pr, hpr_map, hprz⟩ := List.mem_flatMap.mp hz'
            obtain ⟨r, hr_in, rfl⟩ := List.mem_map.mp hpr_map
            obtain ⟨_, _, _, _, hr1, hr2⟩ := hpick_spec r (hrest_P r hr_in)
            have hr_ne_p : r ≠ p := fun e => hp_nmem (e ▸ hr_in)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hprz
            rcases hprz with rfl | rfl
            · rw [hr1]; exact hr_ne_p
            · rw [hr2]; exact hr_ne_p
          refine ⟨?_, ?_, ih hnd_rest hrest_P⟩
          · simp only [List.mem_cons]
            rintro (heq | hmem)
            · exact h12_ne heq
            · exact hdisj_rest (pickPr p).1 hmem hcp1
          · exact fun hmem => hdisj_rest (pickPr p).2 hmem hcp2
    exact haux Psub.toList (Finset.nodup_toList Psub) (fun p hp => Finset.mem_toList.mp hp)
  have hqs_inM : ∀ pr ∈ qs, pr.1 ∈ M.toList ∧ pr.2 ∈ M.toList := by
    intro pr hpr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    have hp_P : p ∈ Psub := Finset.mem_toList.mp hp
    exact ⟨Finset.mem_toList.mpr (hpick_spec p hp_P).1,
      Finset.mem_toList.mpr (hpick_spec p hp_P).2.1⟩
  obtain ⟨ps, hps_mem, hps_sub⟩ :=
    sortedMatchings_complete_aux M.toList.length M.toList rfl (Finset.nodup_toList M)
      qs hqs_nd hqs_inM
  rw [hqs_len] at hps_mem
  have hps_props : ∀ pr ∈ ps,
      (isLateSlot K R pr.1 ∨ isLateSlot K R pr.2) ∧
        corePrefix4 k (a pr.1) = corePrefix4 k (a pr.2) := by
    intro pr hpr
    rcases hps_sub pr hpr with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, _, hl2, hc1, hc2⟩ := hpick_spec p (Finset.mem_toList.mp hp)
      exact ⟨Or.inr hl2, hc1.trans hc2.symm⟩
    · obtain ⟨p, hp, heq⟩ := List.mem_map.mp h2
      obtain ⟨_, _, _, hl2, hc1, hc2⟩ := hpick_spec p (Finset.mem_toList.mp hp)
      have hfst : (pickPr p).1 = pr.2 := congrArg Prod.fst heq
      have hsnd : (pickPr p).2 = pr.1 := congrArg Prod.snd heq
      rw [hfst] at hc1
      rw [hsnd] at hl2 hc2
      exact ⟨Or.inl hl2, hc2.trans hc1.symm⟩
  refine ⟨ps.map (fun pr => if isLateSlot K R pr.2 then pr else (pr.2, pr.1)), ?_, ?_⟩
  · unfold lateMatchingsList
    refine List.mem_map.mpr ⟨ps, List.mem_filter.mpr ⟨hps_mem, ?_⟩, rfl⟩
    exact List.all_eq_true.mpr fun pr hpr => decide_eq_true (hps_props pr hpr).1
  · intro pr' hpr'
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hpr'
    have hcp := (hps_props pr hpr).2
    by_cases hl2 : isLateSlot K R pr.2
    · rw [if_pos hl2]; exact hcp
    · rw [if_neg hl2]; exact hcp.symm

private theorem pairEtaOf_eq_formula (k : Fin 3) :
    pairEtaOf k = (40 : ℚ) / (39 * 16 * ((Event.width k - 1 : ℕ) : ℚ)) := by
  unfold pairEtaOf rho
  have hw : 0 < Event.width k - 1 :=
        (by decide +kernel : ∀ k' : Fin 3, 0 < Event.width k' - 1) k
  have hne : ((Event.width k - 1 : ℕ) : ℚ) ≠ 0 := (Nat.cast_pos.mpr hw).ne'
  field_simp [hne]
  norm_num

/-- Section 3 matching union bound: `E[1_R 1_{D ≥ b} F] ≤ W d^c T_b L_R(F)` for `b < 4`. -/
theorem record_tail_bound (k : Fin 3) {q : ℕ} (hq2 : 2 ≤ q) (z : Reentry.Core k)
    {K : Finset (Fin q)} (hK1 : 1 ≤ K.card) (R : Fin 11 → Fin q → Reentry.Run)
    (F : (Fin q → Site) → ℚ)
    (hFl : Reentry.FlatFn ((Contacts.fromRoute (Reentry.coreWord k z)).site 44) F)
    {b : ℕ} (hb4 : b < 4) :
    (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
      if b ≤ lateMultiGroupCount k K R a
      then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
    ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
      recTotalPrice k K R *
      ((39 : ℚ) / 40) ^ quietSlotCount K R *
      pairTailBound (Event.width k) q b) *
    (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
      (witnessDen k (recordWitness k z K R) : ℚ) *
      ∑ a' ∈ witnessSupport k (recordWitness k z K R),
        F (Reentry.sitesOf (Reentry.routeOf k) a')) := by
  let Base : ℚ :=
    ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
      recTotalPrice k K R * ((39 : ℚ) / 40) ^ quietSlotCount K R)
  let LR : ℚ :=
    (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
      (witnessDen k (recordWitness k z K R) : ℚ) *
      ∑ a' ∈ witnessSupport k (recordWitness k z K R),
        F (Reentry.sitesOf (Reentry.routeOf k) a'))
  have hBase_nn : 0 ≤ Base := by
    dsimp only [Base]
    refine mul_nonneg (mul_nonneg ?_ (recTotalPrice_nonneg k K R)) (by positivity)
    exact Finset.prod_nonneg fun h _ => by unfold Reentry.rootMass; split_ifs <;> positivity
  have hLR_nn : 0 ≤ LR := by
    dsimp only [LR]
    exact mul_nonneg (div_nonneg (NNRat.coe_nonneg _) (NNRat.coe_nonneg _))
      (Finset.sum_nonneg fun _ _ => hFl.nn _)
  have hb0 := pairs_record_bound k z K R F hFl [] List.nodup_nil
    (fun _ h => (List.not_mem_nil h).elim)
  simp only [List.length_nil, pow_zero, mul_one, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, ite_true] at hb0
  have hcap1 :
      (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
        if b ≤ lateMultiGroupCount k K R a
        then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
      Base * LR := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans hb0
    split_ifs
    · exact le_rfl
    · exact hFl.nn _
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · unfold pairTailBound
    rw [if_pos rfl, mul_one]
    exact hcap1
  · unfold pairTailBound
    rw [if_neg hb_pos.ne', if_neg (by omega : ¬ 4 ≤ b)]
    let eta := (40 : ℚ) / (39 * 16 * ((Event.width k - 1 : ℕ) : ℚ))
    let uncapped : ℚ :=
      ((Nat.descFactorial (q - 2) (2 * b) : ℚ) * eta ^ b) /
        ((2 : ℚ) ^ b * (Nat.factorial b : ℚ))
    have hRHS_min :
        (Base * min 1 uncapped) * LR = min (Base * LR) ((Base * uncapped) * LR) := by
      rcases le_total 1 uncapped with h1 | h1
      · rw [min_eq_left h1, mul_one, min_eq_left]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hBase_nn h1) hLR_nn
      · rw [min_eq_right h1, min_eq_right]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h1 hBase_nn).trans_eq (mul_one Base)) hLR_nn
    change _ ≤ (Base * min 1 uncapped) * LR
    rw [hRHS_min]
    refine le_min hcap1 ?_
    obtain ⟨hlen_le, hprops⟩ := lateMatchingsList_props hq2 hK1 R b
    let Llist := lateMatchingsList K R b
    have hpoint : ∀ a ∈ Fintype.piFinset (recSet k z K R 11),
        (if b ≤ lateMultiGroupCount k K R a
         then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ≤
        ((Llist.map fun ps' =>
          if ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
          then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0).sum) := by
      intro a _
      by_cases hD : b ≤ lateMultiGroupCount k K R a
      · rw [if_pos hD]
        obtain ⟨ps₀, hps₀_mem, hps₀_eq⟩ := exists_lateMatching_of_le k K R a hD
        have hmem_val :
            (if ∀ p ∈ ps₀, corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
             then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) ∈
            Llist.map (fun ps' =>
              if ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
              then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0) :=
          List.mem_map.mpr ⟨ps₀, hps₀_mem, rfl⟩
        have hle_sum := list_single_le_sum_rat
          (fun v hv => by
            obtain ⟨ps', _, rfl⟩ := List.mem_map.mp hv
            split_ifs
            · exact hFl.nn _
            · exact le_rfl) hmem_val
        rwa [if_pos hps₀_eq] at hle_sum
      · rw [if_neg hD]
        refine List.sum_nonneg fun v hv => ?_
        obtain ⟨ps', _, rfl⟩ := List.mem_map.mp hv
        split_ifs
        · exact hFl.nn _
        · exact le_rfl
    have hsum_comm : ∀ (ls : List (List (Fin q × Fin q))),
        (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
          ((ls.map fun ps' =>
            if ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
            then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0).sum)) =
        ((ls.map fun ps' =>
          ∑ a ∈ Fintype.piFinset (recSet k z K R 11),
            if ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
            then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0).sum) := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Finset.sum_add_distrib, ih]
    refine (Finset.sum_le_sum hpoint).trans ?_
    rw [hsum_comm]
    have heach :
        ((Llist.map fun ps' =>
          ∑ a ∈ Fintype.piFinset (recSet k z K R 11),
            if ∀ p ∈ ps', corePrefix4 k (a p.1) = corePrefix4 k (a p.2)
            then F (Reentry.sitesOf (Reentry.routeOf k) a) else 0).sum) ≤
        ((Llist.map fun _ => (Base * (pairEtaOf k) ^ b) * LR).sum) := by
      refine List.sum_le_sum fun ps' hps' => ?_
      obtain ⟨hlen_ps, hnd_ps, hlate_ps⟩ := hprops ps' hps'
      have h1 := pairs_record_bound k z K R F hFl ps' hnd_ps hlate_ps
      rwa [hlen_ps] at h1
    rw [list_map_const_sum_rat] at heach
    refine heach.trans ?_
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ b * (Nat.factorial b : ℚ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos b))
    have hlen_q : (Llist.length : ℚ) ≤
        (Nat.descFactorial (q - 2) (2 * b) : ℚ) /
          ((2 : ℚ) ^ b * (Nat.factorial b : ℚ)) := by
      rw [le_div_iff₀ hden_pos]
      exact_mod_cast hlen_le
    have heta_eq : pairEtaOf k = eta := pairEtaOf_eq_formula k
    rw [heta_eq]
    have heta_nn : 0 ≤ eta ^ b := by rw [← heta_eq]; exact pow_nonneg (pairEtaOf_nonneg k) b
    have hmul_len : (Llist.length : ℚ) * ((Base * eta ^ b) * LR) ≤ (Base * uncapped) * LR := by
      have h1 := mul_le_mul_of_nonneg_right hlen_q (mul_nonneg (mul_nonneg hBase_nn heta_nn) hLR_nn)
      refine h1.trans (le_of_eq ?_)
      dsimp only [uncapped]
      ring
    exact hmul_len

/-! ### Section 4: Fee Telescoping, Dyadic `χ` Quota, `d^c` Accounting, and Terminal `CstPhysV2` -/

private theorem pairTailBound_antitone (k : Fin 3) {q : ℕ} (hq28 : q ≤ 28) :
    ∀ i < 4, pairTailBound (Event.width k) q (i + 1) ≤ pairTailBound (Event.width k) q i := by
  intro i hi4
  have hu15 : 15 ≤ Event.width k - 1 :=
    (by decide +kernel : ∀ k' : Fin 3, 15 ≤ Event.width k' - 1) k
  let eta : ℚ := (40 : ℚ) / (39 * 16 * ((Event.width k - 1 : ℕ) : ℚ))
  have heta_nn : 0 ≤ eta := by
    dsimp only [eta]; positivity
  have heta_le : eta ≤ 1 / 234 := by
    dsimp only [eta]
    have h15 : (15 : ℚ) ≤ ((Event.width k - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hu15
    have hden : (39 * 16 * 15 : ℚ) ≤ 39 * 16 * ((Event.width k - 1 : ℕ) : ℚ) := by linarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 40) (by norm_num) hden
    refine h1.trans (by norm_num)
  interval_cases i
  · unfold pairTailBound
    try dsimp only
    exact min_le_left 1 _
  · unfold pairTailBound
    try dsimp only
    refine min_le_min_left 1 ?_
    have hdf : Nat.descFactorial (q - 2) 4 =
        Nat.descFactorial (q - 2) 2 * ((q - 4) * (q - 5)) := by
      rw [show (4 : ℕ) = 2 + 1 + 1 from rfl,
        Nat.descFactorial_succ (q - 2) (2 + 1),
        Nat.descFactorial_succ (q - 2) 2]
      have h1 : q - 2 - 2 = q - 4 := by omega
      have h2 : q - 2 - (2 + 1) = q - 5 := by omega
      rw [h1, h2]
      try ring
    have hprod_le : (((q - 4) * (q - 5) : ℕ) : ℚ) ≤ 552 := by
      have : (q - 4) * (q - 5) ≤ 24 * 23 := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast this.trans (by norm_num)
    rw [hdf]
    push_cast
    have hbase_nn : 0 ≤ (Nat.descFactorial (q - 2) 2 : ℚ) * eta :=
      mul_nonneg (Nat.cast_nonneg _) heta_nn
    have hrat : (((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) * eta) / 4 ≤ 1 := by
      have h1 : ((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) ≤ 552 := by exact_mod_cast hprod_le
      have h2 : ((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) * eta ≤ 552 * (1 / 234) :=
        mul_le_mul h1 heta_le heta_nn (by norm_num)
      linarith
    have hrew :
        ((Nat.descFactorial (q - 2) 2 : ℚ) * (((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ)) *
            eta ^ 2) / ((2 : ℚ) ^ 2 * (Nat.factorial 2 : ℚ)) =
        (((Nat.descFactorial (q - 2) 2 : ℚ) * eta ^ 1) /
            ((2 : ℚ) ^ 1 * (Nat.factorial 1 : ℚ))) *
          ((((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) * eta) / 4) := by
      norm_num [Nat.factorial]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hrat
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 1))
        (by positivity))).trans_eq (mul_one _)
  · unfold pairTailBound
    try dsimp only
    refine min_le_min_left 1 ?_
    have hdf : Nat.descFactorial (q - 2) 6 =
        Nat.descFactorial (q - 2) 4 * ((q - 6) * (q - 7)) := by
      rw [show (6 : ℕ) = 4 + 1 + 1 from rfl,
        Nat.descFactorial_succ (q - 2) (4 + 1),
        Nat.descFactorial_succ (q - 2) 4]
      have h1 : q - 2 - 4 = q - 6 := by omega
      have h2 : q - 2 - (4 + 1) = q - 7 := by omega
      rw [h1, h2]
      try ring
    have hprod_le : (((q - 6) * (q - 7) : ℕ) : ℚ) ≤ 462 := by
      have : (q - 6) * (q - 7) ≤ 22 * 21 := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast this.trans (by norm_num)
    rw [hdf]
    push_cast
    have hbase_nn : 0 ≤ (Nat.descFactorial (q - 2) 4 : ℚ) * eta ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 2)
    have hrat : (((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) * eta) / 6 ≤ 1 := by
      have h1 : ((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) ≤ 462 := by exact_mod_cast hprod_le
      have h2 : ((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) * eta ≤ 462 * (1 / 234) :=
        mul_le_mul h1 heta_le heta_nn (by norm_num)
      linarith
    have hrew :
        ((Nat.descFactorial (q - 2) 4 : ℚ) * (((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ)) *
            eta ^ 3) / ((2 : ℚ) ^ 3 * (Nat.factorial 3 : ℚ)) =
        (((Nat.descFactorial (q - 2) 4 : ℚ) * eta ^ 2) /
            ((2 : ℚ) ^ 2 * (Nat.factorial 2 : ℚ))) *
          ((((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) * eta) / 6) := by
      norm_num [Nat.factorial]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hrat
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 2))
        (by positivity))).trans_eq (mul_one _)
  · unfold pairTailBound
    try dsimp only
    exact le_min zero_le_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 3))
      (by norm_num [Nat.factorial]))

private theorem tauIdx_mono {q s : ℕ} :
    tauIdx q s 0 ≤ tauIdx q s 1 ∧
      tauIdx q s 1 ≤ tauIdx q s 2 ∧
      tauIdx q s 2 ≤ tauIdx q s 3 := by
  unfold tauIdx
  refine ⟨min_le_min_left _ (by omega), min_le_min_left _ (by omega), min_le_left _ _⟩

private theorem chiQuota_antitone {q : ℕ} {τ₁ τ₂ : ℕ} (hle : τ₁ ≤ τ₂) :
    Reentry.chiQuota q τ₂ ≤ Reentry.chiQuota q τ₁ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp [Reentry.chiQuota]
  · unfold Reentry.chiQuota
    have hden1 : (0 : ℚ) < (q : ℚ) + 30 * (τ₁ : ℚ) := by positivity
    have hden_le : (q : ℚ) + 30 * (τ₁ : ℚ) ≤ (q : ℚ) + 30 * (τ₂ : ℚ) := by
      have : (τ₁ : ℚ) ≤ (τ₂ : ℚ) := Nat.cast_le.mpr hle
      linarith
    exact div_le_div_of_nonneg_left (by positivity) hden1 hden_le

private theorem chiQuota_tauIdx_bounds {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (s i : ℕ) :
    1 ≤ Reentry.chiQuota q (tauIdx q s i) ∧ Reentry.chiQuota q (tauIdx q s i) ≤ 8 := by
  have hτ_lo : 1 ≤ tauIdx q s i := by
    unfold tauIdx
    split_ifs
    · omega
    · exact le_min (by omega) (by omega)
  have hτ_hi : 2 * tauIdx q s i ≤ q := by
    have hle : tauIdx q s i ≤ q / 2 := by
      unfold tauIdx
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    omega
  unfold Reentry.chiQuota
  have hden_pos : (0 : ℚ) < (q : ℚ) + 30 * (tauIdx q s i : ℚ) := by positivity
  have hτq_lo : (1 : ℚ) ≤ (tauIdx q s i : ℚ) := Nat.cast_le.mpr hτ_lo
  have hτq_hi : (2 : ℚ) * (tauIdx q s i : ℚ) ≤ (q : ℚ) := by exact_mod_cast hτ_hi
  have hqq28 : (q : ℚ) ≤ 28 := Nat.cast_le.mpr hq28
  exact ⟨(one_le_div hden_pos).mpr (by linarith), (div_le_iff₀ hden_pos).mpr (by linarith)⟩

private theorem chiShift_spec {χ : ℚ} (hlo : 1 ≤ χ) (hhi : χ ≤ 8) :
    chiShift χ < 3 ∧
      (2 : ℚ) ^ (chiShift χ : ℤ) ≤ χ ∧
      χ ≤ (2 : ℚ) ^ ((chiShift χ : ℤ) + 1) := by
  unfold chiShift
  by_cases h4 : (4 : ℚ) ≤ χ
  · rw [if_pos h4]; norm_num; exact ⟨h4, hhi⟩
  · rw [if_neg h4]
    by_cases h2 : (2 : ℚ) ≤ χ
    · rw [if_pos h2]; norm_num; exact ⟨h2, le_of_not_ge h4⟩
    · rw [if_neg h2]; norm_num; exact ⟨hlo, le_of_not_ge h2⟩

private theorem guardFeeScaled_flat {q : ℕ} {θ z₀ : ℚ} (hθ : 0 ≤ θ) (hz₀ : 0 ≤ z₀) (c : Site) :
    Reentry.FlatFn c (fun e : Fin q → Site =>
      (Reentry.guardLaw (Fin q)).ev fun col =>
        Moment.fee θ (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))) where
  nn _ := Finset.sum_nonneg fun col _ =>
    mul_nonneg ((Reentry.guardLaw (Fin q)).pos col)
      (fee_nonneg hθ (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _)))
  flat e j s hc hr := by
    refine Finset.sum_congr rfl fun col _ => ?_
    try dsimp only
    rw [Reentry.fraction_update, Reentry.fraction_update,
      Reentry.pass_update_eq PhysicalRanks.uniform (PhysicalRanks.realize c) _ j
        (Reentry.inert hc hr (col j)) (Reentry.inert_succ c (col j))]
  mono e j v _ := by
    refine Reentry.ev_mono _ fun col => ?_
    refine Moment.fee_mono hθ (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _))
      (mul_le_mul_of_nonneg_left ?_ hz₀)
    rw [Reentry.fraction_update, Reentry.fraction_update]
    exact Reentry.pass_update_mono PhysicalRanks.uniform (PhysicalRanks.realize c)
      Reentry.uniform_nonneg _ j _ (Reentry.inert_succ c (col j))
  cen e j := by
    refine Reentry.ev_mono _ fun col => ?_
    refine Moment.fee_mono hθ (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _))
      (mul_le_mul_of_nonneg_left ?_ hz₀)
    rw [Reentry.fraction_update, Reentry.fraction_update]
    exact Reentry.pass_update_mono PhysicalRanks.uniform (PhysicalRanks.realize c)
      Reentry.uniform_nonneg _ j _ (Reentry.inert_succ c (col j))

private theorem guardFeeDiff_flat {q : ℕ} {θ' θ z₀ : ℚ}
    (hθ' : 0 ≤ θ') (hle : θ' ≤ θ) (hz₀ : 0 ≤ z₀) (c : Site) :
    Reentry.FlatFn c (fun e : Fin q → Site =>
      (Reentry.guardLaw (Fin q)).ev fun col =>
        Moment.fee θ' (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col))) -
          Moment.fee θ (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))) where
  nn _ := Finset.sum_nonneg fun col _ =>
    mul_nonneg ((Reentry.guardLaw (Fin q)).pos col)
      (fee_diff_nonneg hθ' hle (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _)))
  flat e j s hc hr := by
    refine Finset.sum_congr rfl fun col _ => ?_
    try dsimp only
    rw [Reentry.fraction_update, Reentry.fraction_update,
      Reentry.pass_update_eq PhysicalRanks.uniform (PhysicalRanks.realize c) _ j
        (Reentry.inert hc hr (col j)) (Reentry.inert_succ c (col j))]
  mono e j v _ := by
    refine Reentry.ev_mono _ fun col => ?_
    refine fee_diff_mono hθ' hle (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _))
      (mul_le_mul_of_nonneg_left ?_ hz₀)
    rw [Reentry.fraction_update, Reentry.fraction_update]
    exact Reentry.pass_update_mono PhysicalRanks.uniform (PhysicalRanks.realize c)
      Reentry.uniform_nonneg _ j _ (Reentry.inert_succ c (col j))
  cen e j := by
    refine Reentry.ev_mono _ fun col => ?_
    refine fee_diff_mono hθ' hle (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _))
      (mul_le_mul_of_nonneg_left ?_ hz₀)
    rw [Reentry.fraction_update, Reentry.fraction_update]
    exact Reentry.pass_update_mono PhysicalRanks.uniform (PhysicalRanks.realize c)
      Reentry.uniform_nonneg _ j _ (Reentry.inert_succ c (col j))

private theorem quotaStepWt_sum_eq (u q s i : ℕ) {hq2 : 2 ≤ q} {hq28 : q ≤ 28}
    (g : ℕ → ℚ) :
    (∑ v : Fin 4, quotaStepWt u q s i v * g v.val) =
      let dT := pairTailBound u q i - pairTailBound u q (i + 1)
      let χ := Reentry.chiQuota q (tauIdx q s i)
      let j := chiShift χ
      dT * (((2 : ℚ) - χ / (2 : ℚ) ^ j) * g j +
        (χ / (2 : ℚ) ^ j - 1) * g (j + 1)) := by
  have hchi_eq : chiQuotaRat q (tauIdx q s i) = Reentry.chiQuota q (tauIdx q s i) := rfl
  obtain ⟨hlo, hhi⟩ := chiQuota_tauIdx_bounds hq2 hq28 s i
  have hj3 : chiShift (Reentry.chiQuota q (tauIdx q s i)) < 3 := (chiShift_spec hlo hhi).1
  unfold quotaStepWt
  rw [hchi_eq]
  let j := chiShift (Reentry.chiQuota q (tauIdx q s i))
  have hj4 : j < 4 := by omega
  have hj1_4 : j + 1 < 4 := by omega
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  have hs1 : (∑ v : Fin 4,
      if v.val = j then
        (pairTailBound u q i - pairTailBound u q (i + 1)) *
          (2 - Reentry.chiQuota q (tauIdx q s i) / (2 : ℚ) ^ j) * g v.val
      else 0) =
      (pairTailBound u q i - pairTailBound u q (i + 1)) *
        (2 - Reentry.chiQuota q (tauIdx q s i) / (2 : ℚ) ^ j) * g j := by
    rw [Finset.sum_eq_single ⟨j, hj4⟩]
    · simp
    · intro v _ hne; exact if_neg (fun h => hne (Fin.ext h))
    · intro hna; exact (hna (Finset.mem_univ _)).elim
  have hs2 : (∑ v : Fin 4,
      if v.val = j + 1 then
        (pairTailBound u q i - pairTailBound u q (i + 1)) *
          (Reentry.chiQuota q (tauIdx q s i) / (2 : ℚ) ^ j - 1) * g v.val
      else 0) =
      (pairTailBound u q i - pairTailBound u q (i + 1)) *
        (Reentry.chiQuota q (tauIdx q s i) / (2 : ℚ) ^ j - 1) * g (j + 1) := by
    rw [Finset.sum_eq_single ⟨j + 1, hj1_4⟩]
    · simp
    · intro v _ hne; exact if_neg (fun h => hne (Fin.ext h))
    · intro hna; exact (hna (Finset.mem_univ _)).elim
  change (∑ v : Fin 4, if v.val = j then _ else 0) +
      (∑ v : Fin 4, if v.val = j + 1 then _ else 0) = _
  rw [hs1, hs2]
  try ring

theorem analyticQuotaU_nonneg (k : Fin 3) {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (s : ℕ) (v : Fin 4) :
    0 ≤ analyticQuotaU (Event.width k) q s v := by
  have hstep_nn : ∀ i < 4, 0 ≤ quotaStepWt (Event.width k) q s i v := by
    intro i hi4
    have hdT : 0 ≤ pairTailBound (Event.width k) q i - pairTailBound (Event.width k) q (i + 1) :=
      sub_nonneg.mpr (pairTailBound_antitone k hq28 i hi4)
    obtain ⟨hlo, hhi⟩ := chiQuota_tauIdx_bounds hq2 hq28 s i
    obtain ⟨_, h2lo, h2hi⟩ := chiShift_spec hlo hhi
    have hsec := fee_dyadic_secant (θ := 0) (z := 0) le_rfl le_rfl
      (chiShift (Reentry.chiQuota q (tauIdx q s i)) : ℤ) h2lo h2hi
    rw [zpow_natCast] at hsec
    unfold quotaStepWt
    have hchi_eq : chiQuotaRat q (tauIdx q s i) = Reentry.chiQuota q (tauIdx q s i) := rfl
    rw [hchi_eq]
    refine add_nonneg ?_ ?_
    · split_ifs; exact mul_nonneg hdT hsec.1; exact le_rfl
    · split_ifs; exact mul_nonneg hdT hsec.2.1; exact le_rfl
  unfold analyticQuotaU
  exact add_nonneg
    (add_nonneg (add_nonneg (hstep_nn 0 (by norm_num)) (hstep_nn 1 (by norm_num)))
      (hstep_nn 2 (by norm_num)))
    (hstep_nn 3 (by norm_num))

theorem analyticQuotaU_sum_eq_one {u q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (s : ℕ) :
    (∑ v : Fin 4, analyticQuotaU u q s v) = 1 := by
  have hstep : ∀ i, (∑ v : Fin 4, quotaStepWt u q s i v) =
      pairTailBound u q i - pairTailBound u q (i + 1) := by
    intro i
    have h := quotaStepWt_sum_eq u q s i (hq2 := hq2) (hq28 := hq28) (fun _ => (1 : ℚ))
    simp only [mul_one] at h
    rw [h]
    ring
  unfold analyticQuotaU
  simp only [Finset.sum_add_distrib]
  rw [hstep 0, hstep 1, hstep 2, hstep 3]
  have hT0 : pairTailBound u q 0 = 1 := if_pos rfl
  have hT4 : pairTailBound u q 4 = 0 := by
    unfold pairTailBound; rw [if_neg (by norm_num), if_pos le_rfl]
  rw [hT0, hT4]
  ring

/-- Master Section 4 bound on a complete 11-block record `R`: bounds the `χ(τ)`-scaled guard fee
    sum over `piFinset (recSet k z K R 11)` by the 4-shift `analyticQuotaU` mixture on the single
    terminal witness `recordWitness k z K R`. -/
theorem record_quota_fee_le (k : Fin 3) {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (z : Reentry.Core k) {K : Finset (Fin q)} (hK1 : 1 ≤ K.card)
    (R : Fin 11 → Fin q → Reentry.Run)
    {θ₀ z₀ : ℚ} (hθ₀ : 0 ≤ θ₀) (hz₀ : 0 ≤ z₀) :
    (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
      (Reentry.guardLaw (Fin q)).ev (fun col =>
        Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
          (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) col))) ≤
    ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
      recTotalPrice k K R * ((39 : ℚ) / 40) ^ quietSlotCount K R) *
    ∑ v : Fin 4,
      analyticQuotaU (Event.width k) q (seenAtThree K R) v *
        (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
          (witnessDen k (recordWitness k z K R) : ℚ) *
          ∑ a' ∈ witnessSupport k (recordWitness k z K R),
            (Reentry.guardLaw (Fin q)).ev (fun col =>
              Moment.fee ((2 : ℚ) ^ v.val * θ₀)
                (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a')).g
                  (Reentry.coreWord k z) col))) := by
  let u := Event.width k
  let s₃ := seenAtThree K R
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  let c := w.site 44
  let w_R := recordWitness k z K R
  let Base : ℚ :=
    (∏ h : Fin q, Reentry.rootMass u K h) * recTotalPrice k K R *
      ((39 : ℚ) / 40) ^ quietSlotCount K R
  let normW : ℚ := ((rhoNN ^ witnessNPend w_R : ℚ≥0) : ℚ) / (witnessDen k w_R : ℚ)
  have hnormW_nn : 0 ≤ normW := div_nonneg (NNRat.coe_nonneg _) (NNRat.coe_nonneg _)
  have hBase_nn : 0 ≤ Base := by
    dsimp only [Base]
    refine mul_nonneg (mul_nonneg ?_ (recTotalPrice_nonneg k K R)) (by positivity)
    exact Finset.prod_nonneg fun h _ => by unfold Reentry.rootMass; split_ifs <;> positivity
  let χ_i (i : ℕ) : ℚ := Reentry.chiQuota q (tauIdx q s₃ i)
  have hχ_nn : ∀ i, 0 ≤ χ_i i := fun i => chiQuota_nonneg q _
  obtain ⟨hτ01, hτ12, hτ23⟩ := tauIdx_mono (q := q) (s := s₃)
  have hχ01 : χ_i 1 ≤ χ_i 0 := chiQuota_antitone hτ01
  have hχ12 : χ_i 2 ≤ χ_i 1 := chiQuota_antitone hτ12
  have hχ23 : χ_i 3 ≤ χ_i 2 := chiQuota_antitone hτ23
  let F_i (i : ℕ) (e : Fin q → Site) : ℚ :=
    (Reentry.guardLaw (Fin q)).ev fun col =>
      Moment.fee (θ₀ * χ_i i) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))
  let D_1 (e : Fin q → Site) : ℚ :=
    (Reentry.guardLaw (Fin q)).ev fun col =>
      Moment.fee (θ₀ * χ_i 1) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col))) -
        Moment.fee (θ₀ * χ_i 0) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))
  let D_2 (e : Fin q → Site) : ℚ :=
    (Reentry.guardLaw (Fin q)).ev fun col =>
      Moment.fee (θ₀ * χ_i 2) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col))) -
        Moment.fee (θ₀ * χ_i 1) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))
  let D_3 (e : Fin q → Site) : ℚ :=
    (Reentry.guardLaw (Fin q)).ev fun col =>
      Moment.fee (θ₀ * χ_i 3) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col))) -
        Moment.fee (θ₀ * χ_i 2) (z₀ * PhysicalRanks.fraction c (Reentry.couple (e, col)))
  have hD_eq : ∀ (e : Fin q → Site),
      D_1 e = F_i 1 e - F_i 0 e ∧ D_2 e = F_i 2 e - F_i 1 e ∧ D_3 e = F_i 3 e - F_i 2 e := by
    intro e
    unfold D_1 D_2 D_3 F_i Short2755.Primary.RateAudit.Law.ev
    refine ⟨?_, ?_, ?_⟩ <;> simp_rw [mul_sub, Finset.sum_sub_distrib]
  -- Pointwise telescoping on each `a ∈ piFinset (recSet 11)`
  have htele_a : ∀ a ∈ Fintype.piFinset (recSet k z K R 11),
      (Reentry.guardLaw (Fin q)).ev (fun col =>
        Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
          (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) col)) ≤
      F_i 0 (Reentry.sitesOf (Reentry.routeOf k) a) +
        (if 1 ≤ lateMultiGroupCount k K R a then D_1 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) +
        (if 2 ≤ lateMultiGroupCount k K R a then D_2 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) +
        (if 3 ≤ lateMultiGroupCount k K R a then D_3 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) := by
    intro a ha
    have ha_fib : a ∈ coreSetFiber k q z.1 K := by
      rw [← recRootSet_piFinset_eq_coreSetFiber]
      rw [Fintype.mem_piFinset] at ha ⊢
      exact fun h => recSet_subset_le k z K R (Nat.zero_le 11) h (ha h)
    have htau_le := tau4_le_of_record k hq2 z hK1 R ha_fib
    have hg_eq : ∀ col,
        (Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) col =
          PhysicalRanks.fraction c
            (Reentry.couple (Reentry.sitesOf (Reentry.routeOf k) a, col)) := fun _ => rfl
    simp_rw [hg_eq]
    obtain ⟨hd1, hd2, hd3⟩ := hD_eq (Reentry.sitesOf (Reentry.routeOf k) a)
    rw [hd1, hd2, hd3]
    have hpick_idx : ∃ idx : Fin 4,
        Reentry.tau4 k a ≤ tauIdx q s₃ idx.val ∧
        F_i idx.val (Reentry.sitesOf (Reentry.routeOf k) a) =
          F_i 0 (Reentry.sitesOf (Reentry.routeOf k) a) +
            (if 1 ≤ lateMultiGroupCount k K R a then F_i 1 (Reentry.sitesOf (Reentry.routeOf k) a) -
              F_i 0 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) +
            (if 2 ≤ lateMultiGroupCount k K R a then F_i 2 (Reentry.sitesOf (Reentry.routeOf k) a) -
              F_i 1 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) +
            (if 3 ≤ lateMultiGroupCount k K R a then F_i 3 (Reentry.sitesOf (Reentry.routeOf k) a) -
              F_i 2 (Reentry.sitesOf (Reentry.routeOf k) a) else 0) := by
      rcases hD : lateMultiGroupCount k K R a with _ | _ | _ | d'
      · rw [hD] at htau_le
        refine ⟨⟨0, by norm_num⟩, ?_, by simp⟩
        simpa [tauIdx, s₃] using htau_le
      · rw [hD] at htau_le
        refine ⟨⟨1, by norm_num⟩, ?_, by norm_num <;> ring⟩
        simpa [tauIdx, s₃] using htau_le
      · rw [hD] at htau_le
        refine ⟨⟨2, by norm_num⟩, ?_, by norm_num <;> ring⟩
        simpa [tauIdx, s₃] using htau_le
      · refine ⟨⟨3, by norm_num⟩, ?_, ?_⟩
        · simpa [tauIdx] using tau4_le_half k a
        · have h1 : 1 ≤ d' + 3 := by omega
          have h2 : 2 ≤ d' + 3 := by omega
          have h3 : 3 ≤ d' + 3 := by omega
          rw [if_pos h1, if_pos h2, if_pos h3]
          try ring
    obtain ⟨idx, htau_idx, htele_eq⟩ := hpick_idx
    rw [← htele_eq]
    refine Reentry.ev_mono _ fun col => ?_
    exact Draw2754P.DiagLemmas.fee_antitone
      (mul_nonneg hθ₀ (hχ_nn idx.val))
      (mul_le_mul_of_nonneg_left (chiQuota_antitone htau_idx) hθ₀)
      (mul_nonneg hz₀ (PhysicalRanks.fractionPos _ _))
  -- Sum over `a` and apply `record_tail_bound` for `b = 0, 1, 2, 3`
  have hsum_tele := Finset.sum_le_sum htele_a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_tele
  have hb0 := record_tail_bound k hq2 z hK1 R (F_i 0)
    (guardFeeScaled_flat (mul_nonneg hθ₀ (hχ_nn 0)) hz₀ c) (b := 0) (by norm_num)
  simp only [Nat.zero_le, ite_true] at hb0
  have hb1 := record_tail_bound k hq2 z hK1 R D_1
    (guardFeeDiff_flat (mul_nonneg hθ₀ (hχ_nn 1))
      (mul_le_mul_of_nonneg_left hχ01 hθ₀) hz₀ c) (b := 1) (by norm_num)
  have hb2 := record_tail_bound k hq2 z hK1 R D_2
    (guardFeeDiff_flat (mul_nonneg hθ₀ (hχ_nn 2))
      (mul_le_mul_of_nonneg_left hχ12 hθ₀) hz₀ c) (b := 2) (by norm_num)
  have hb3 := record_tail_bound k hq2 z hK1 R D_3
    (guardFeeDiff_flat (mul_nonneg hθ₀ (hχ_nn 3))
      (mul_le_mul_of_nonneg_left hχ23 hθ₀) hz₀ c) (b := 3) (by norm_num)
  let L_F (i : ℕ) : ℚ :=
    normW * ∑ a' ∈ witnessSupport k w_R, F_i i (Reentry.sitesOf (Reentry.routeOf k) a')
  have hL_D1 : normW * (∑ a' ∈ witnessSupport k w_R, D_1 (Reentry.sitesOf (Reentry.routeOf k) a')) =
      L_F 1 - L_F 0 := by
    dsimp only [L_F]
    rw [Finset.sum_congr rfl (fun a' _ => (hD_eq _).1), Finset.sum_sub_distrib, mul_sub]
  have hL_D2 : normW * (∑ a' ∈ witnessSupport k w_R, D_2 (Reentry.sitesOf (Reentry.routeOf k) a')) =
      L_F 2 - L_F 1 := by
    dsimp only [L_F]
    rw [Finset.sum_congr rfl (fun a' _ => (hD_eq _).2.1), Finset.sum_sub_distrib, mul_sub]
  have hL_D3 : normW * (∑ a' ∈ witnessSupport k w_R, D_3 (Reentry.sitesOf (Reentry.routeOf k) a')) =
      L_F 3 - L_F 2 := by
    dsimp only [L_F]
    rw [Finset.sum_congr rfl (fun a' _ => (hD_eq _).2.2), Finset.sum_sub_distrib, mul_sub]
  have hT0 : pairTailBound u q 0 = 1 := if_pos rfl
  have hT4 : pairTailBound u q 4 = 0 := by
    unfold pairTailBound; rw [if_neg (by norm_num), if_pos le_rfl]
  have hEq3 :
      (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
        (Reentry.guardLaw (Fin q)).ev (fun col =>
          Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
            (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) col))) ≤
      Base *
        (((pairTailBound u q 0 - pairTailBound u q 1) * L_F 0) +
         ((pairTailBound u q 1 - pairTailBound u q 2) * L_F 1) +
         ((pairTailBound u q 2 - pairTailBound u q 3) * L_F 2) +
         ((pairTailBound u q 3 - pairTailBound u q 4) * L_F 3)) := by
    have hcomb := add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3
    change _ ≤ (Base * pairTailBound u q 0) * L_F 0 +
      (Base * pairTailBound u q 1) * (normW * ∑ a' ∈ witnessSupport k w_R, D_1 _) +
      (Base * pairTailBound u q 2) * (normW * ∑ a' ∈ witnessSupport k w_R, D_2 _) +
      (Base * pairTailBound u q 3) * (normW * ∑ a' ∈ witnessSupport k w_R, D_3 _) at hcomb
    rw [hL_D1, hL_D2, hL_D3] at hcomb
    refine (hsum_tele.trans hcomb).trans (le_of_eq ?_)
    rw [hT0, hT4]
    try ring
  -- Now apply `fee_dyadic_secant` to each `L_F i` (`i = 0, 1, 2, 3`)
  let L_pow (sh : ℕ) : ℚ :=
    normW * ∑ a' ∈ witnessSupport k w_R,
      (Reentry.guardLaw (Fin q)).ev fun col =>
        Moment.fee ((2 : ℚ) ^ sh * θ₀)
          (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a')).g (Reentry.coreWord k z) col)
  have hsec_i : ∀ i < 4,
      (pairTailBound u q i - pairTailBound u q (i + 1)) * L_F i ≤
        ∑ v : Fin 4, quotaStepWt u q s₃ i v * L_pow v.val := by
    intro i hi4
    rw [quotaStepWt_sum_eq u q s₃ i (hq2 := hq2) (hq28 := hq28) L_pow]
    try dsimp only
    have hdT_nn : 0 ≤ pairTailBound u q i - pairTailBound u q (i + 1) :=
      sub_nonneg.mpr (pairTailBound_antitone k hq28 i hi4)
    refine mul_le_mul_of_nonneg_left ?_ hdT_nn
    obtain ⟨hlo, hhi⟩ := chiQuota_tauIdx_bounds hq2 hq28 s₃ i
    obtain ⟨_, h2lo, h2hi⟩ := chiShift_spec hlo hhi
    let j := chiShift (χ_i i)
    dsimp only [L_F, L_pow]
    rw [show ∀ (A B X Y : ℚ), A * (normW * X) + B * (normW * Y) = normW * (A * X + B * Y) from
        fun A B X Y => by ring]
    refine mul_le_mul_of_nonneg_left ?_ hnormW_nn
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a' _ => ?_
    unfold F_i Short2755.Primary.RateAudit.Law.ev
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun col _ => ?_
    try dsimp only
    have hg_eq : (Reentry.guardData (Reentry.routeOf k ∘ a')).g (Reentry.coreWord k z) col =
        PhysicalRanks.fraction c
          (Reentry.couple (Reentry.sitesOf (Reentry.routeOf k) a', col)) := rfl
    rw [hg_eq, mul_comm θ₀ (χ_i i)]
    have hsec := fee_dyadic_secant hθ₀
      (mul_nonneg hz₀ (PhysicalRanks.fractionPos c
        (Reentry.couple (Reentry.sitesOf (Reentry.routeOf k) a', col)))) (j : ℤ) h2lo h2hi
    have hp_j : (2 : ℚ) ^ (j : ℤ) = (2 : ℚ) ^ j := zpow_natCast 2 j
    have hp_j1 : (2 : ℚ) ^ ((j : ℤ) + 1) = (2 : ℚ) ^ (j + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
    have hfee_le := hsec.2.2.2.2
    try dsimp only at hfee_le
    rw [hp_j, hp_j1] at hfee_le
    have hmul_col := mul_le_mul_of_nonneg_left hfee_le ((Reentry.guardLaw (Fin q)).pos col)
    first
      | exact hmul_col.trans_eq (by ring)
      | linarith
  refine hEq3.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hBase_nn
  have h4sum := add_le_add
    (add_le_add (add_le_add (hsec_i 0 (by norm_num)) (hsec_i 1 (by norm_num)))
      (hsec_i 2 (by norm_num)))
    (hsec_i 3 (by norm_num))
  refine h4sum.trans (le_of_eq ?_)
  unfold analyticQuotaU
  simp_rw [add_mul, Finset.sum_add_distrib]
  rfl

/-- Count `m_b` of noncentral activations (`kind ≠ .center ∧ R b h ≠ .dark`) in block `b`. -/
def noncentralActCount {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (b : Fin 11) : ℕ :=
  (Finset.univ.filter fun h : Fin q =>
    Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
      R b h ≠ .dark).card

/-- Quiet-discount accounting: `d^c ≤ d^(q - k₀) ∏_{b < 11} ρ^(m_b)`. -/
theorem quiet_discount_le_activations {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) :
    ((39 : ℚ) / 40) ^ quietSlotCount K R ≤
      ((39 : ℚ) / 40) ^ (q - K.card) *
        ∏ b : Fin 11, rho ^ noncentralActCount K R b := by
  let Qset := Finset.univ.filter (isQuietSlot K R)
  let Aset := Finset.univ.filter fun h : Fin q => h ∉ K ∧ ¬ isQuietSlot K R h
  have hpart : Kᶜ = Qset ∪ Aset := by
    ext h
    simp only [Finset.mem_compl, Qset, Aset, Finset.mem_union, mem_filter_iff,
      Finset.mem_univ, true_and]
    constructor
    · intro hnK
      by_cases hq : isQuietSlot K R h
      · exact Or.inl hq
      · exact Or.inr ⟨hnK, hq⟩
    · rintro (hq | ⟨hnK, _⟩)
      · exact hq.1
      · exact hnK
  have hdisj : Disjoint Qset Aset :=
    Finset.disjoint_left.mpr fun _ hq ha => (mem_filter_iff.mp ha).2.2 (mem_filter_iff.mp hq).2
  have hKc_card : q - K.card = quietSlotCount K R + Aset.card := by
    have hc : (Kᶜ).card = q - K.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [← hc, hpart, Finset.card_union_of_disjoint hdisj]
    try rfl
  -- Inject `Aset` into `Σ b : Fin 11, noncentralActSet b` via first non-dark block
  have hA_le_sum : Aset.card ≤ ∑ b : Fin 11, noncentralActCount K R b := by
    have hfirst : ∀ h ∈ Aset,
        ∃ b₀ : Fin 11,
          Reentry.Paired.ChainHistory.kind b₀.val (recStatus K R b₀.val h) ≠ .center ∧
            R b₀ h ≠ .dark := by
      intro h hh
      obtain ⟨_, hnK, hnq⟩ := mem_filter_iff.mp hh
      let actB : Finset (Fin 11) := Finset.univ.filter fun b : Fin 11 => R b h ≠ .dark
      have hne_B : actB.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hnq ⟨hnK, fun b => ?_⟩
        by_contra hnd
        have hb_mem : b ∈ actB := mem_filter_iff.mpr ⟨Finset.mem_univ b, hnd⟩
        rw [hemp] at hb_mem
        exact Finset.notMem_empty b hb_mem
      let b₀ := actB.min' hne_B
      have hb₀_nd : R b₀ h ≠ .dark :=
        (mem_filter_iff.mp (Finset.min'_mem actB hne_B)).2
      have hb₀_dark : ∀ b : Fin 11, b.val < b₀.val → R b h = .dark := by
        intro b hlt
        by_contra hnd
        exact (not_le_of_gt hlt)
          (Finset.min'_le actB b (mem_filter_iff.mpr ⟨Finset.mem_univ b, hnd⟩))
      have hpend : recStatus K R b₀.val h = .pending :=
        (recStatus_eq_pending_iff K R h b₀.val b₀.isLt.le).mpr ⟨hnK, hb₀_dark⟩
      refine ⟨b₀, ?_, hb₀_nd⟩
      rw [hpend]
      exact (by decide : Reentry.Paired.ChainHistory.Kind.free ≠
        Reentry.Paired.ChainHistory.Kind.center)
    have hsub : Aset ⊆ Finset.univ.biUnion (fun b : Fin 11 =>
        Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧ R b h ≠ .dark) := by
      intro h hh
      obtain ⟨b₀, hnc, hnd⟩ := hfirst h hh
      exact Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_univ b₀,
        mem_filter_iff.mpr ⟨Finset.mem_univ h, hnc, hnd⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hpow_sum : (∏ b : Fin 11, rho ^ noncentralActCount K R b) =
      rho ^ (∑ b : Fin 11, noncentralActCount K R b) := by
    have haux : ∀ S : Finset (Fin 11),
        (∏ b ∈ S, rho ^ noncentralActCount K R b) =
          rho ^ (∑ b ∈ S, noncentralActCount K R b) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b S hb ih =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, pow_add]
    exact haux Finset.univ
  rw [hpow_sum, hKc_card, pow_add, mul_assoc]
  have hcancel : ((39 : ℚ) / 40) ^ Aset.card * rho ^ Aset.card = 1 := by
    rw [← mul_pow]
    unfold rho
    norm_num
  have hpow_le : rho ^ Aset.card ≤ rho ^ (∑ b : Fin 11, noncentralActCount K R b) :=
    pow_le_pow_right₀ (by unfold rho; norm_num) hA_le_sum
  calc ((39 : ℚ) / 40) ^ quietSlotCount K R
      = ((39 : ℚ) / 40) ^ quietSlotCount K R *
          (((39 : ℚ) / 40) ^ Aset.card * rho ^ Aset.card) := by rw [hcancel, mul_one]
    _ ≤ ((39 : ℚ) / 40) ^ quietSlotCount K R *
          (((39 : ℚ) / 40) ^ Aset.card *
            rho ^ (∑ b : Fin 11, noncentralActCount K R b)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)

/-- Verified `quota` lists evaluate identically to `analyticQuotaU`. -/
theorem quotaList_sum_eq_analyticQuota {u q : ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hcert : checkQuotaTable u q quota = true) {s : ℕ} (hs : s ≤ q) (g : ℕ → ℚ) :
    (∑ v : Fin 4, analyticQuotaU u q s v * g v.val) =
      ((quota s).map fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * g mx.1).sum := by
  unfold checkQuotaTable at hcert
  have hrow : checkQuotaRow u q s (quota s) = true :=
    List.all_eq_true.mp hcert s (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  unfold checkQuotaRow at hrow
  obtain ⟨hall, hsums⟩ := Bool.and_eq_true_iff.mp hrow
  have hs3 := (Bool.and_eq_true_iff.mp hsums).2
  have h012 := (Bool.and_eq_true_iff.mp hsums).1
  have hs2 := (Bool.and_eq_true_iff.mp h012).2
  have h01 := (Bool.and_eq_true_iff.mp h012).1
  have hs0 := (Bool.and_eq_true_iff.mp h01).1
  have hs1 := (Bool.and_eq_true_iff.mp h01).2
  have he0 := of_decide_eq_true hs0
  have he1 := of_decide_eq_true hs1
  have he2 := of_decide_eq_true hs2
  have he3 := of_decide_eq_true hs3
  have hlt4 : ∀ mx ∈ quota s, mx.1 < 4 :=
    fun mx hmx => (of_decide_eq_true (List.all_eq_true.mp hall mx hmx)).1
  have hpart : ∀ (row : List (ℕ × ℕ × ℕ)),
      (∀ mx ∈ row, mx.1 < 4) →
      ((row.map fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * g mx.1).sum) =
        (((row.filter fun mx => mx.1 == 0).map fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum) * g 0 +
        (((row.filter fun mx => mx.1 == 1).map fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum) * g 1 +
        (((row.filter fun mx => mx.1 == 2).map fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum) * g 2 +
        (((row.filter fun mx => mx.1 == 3).map fun mx => (mx.2.1 : ℚ) / (mx.2.2 : ℚ)).sum) * g 3 := by
    intro row
    induction row with
    | nil => intro _; simp
    | cons mx mxs ih =>
        intro hlt
        have h0 : mx.1 < 4 := hlt mx (List.mem_cons_self ..)
        have hrest : ∀ y ∈ mxs, y.1 < 4 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, ih hrest, List.filter_cons]
        interval_cases hmx1 : mx.1 <;>
          simp only [beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false,
            List.map_cons, List.sum_cons, show (0 == 1) = false by decide,
            show (0 == 2) = false by decide, show (0 == 3) = false by decide,
            show (1 == 0) = false by decide, show (1 == 2) = false by decide,
            show (1 == 3) = false by decide, show (2 == 0) = false by decide,
            show (2 == 1) = false by decide, show (2 == 3) = false by decide,
            show (3 == 0) = false by decide, show (3 == 1) = false by decide,
            show (3 == 2) = false by decide] <;>
          ring
  rw [hpart (quota s) hlt4, he0, he1, he2, he3, Fin.sum_univ_four]
  try rfl

/-- Terminal comparison at block 11: any admissible `w : WitnessV2 k q 11` is bounded by
    `CstPhysV2 k q Oe 11 s r / 2^40` for `r ≤ 48`. -/
theorem witness_guard_le_cstPhysV2 (k : Fin 3) {q : ℕ} (Oe : ExactOffers)
    {s : Mix.State} {w : WitnessV2 k q 11} (hw : validWitnessV2 k q 11 s w)
    {r : ℕ} (hr : r ≤ 48) :
    (((rhoNN ^ witnessNPend w : ℚ≥0) : ℚ) / (witnessDen k w : ℚ)) *
      (∑ a' ∈ witnessSupport k w,
        (Reentry.guardLaw (Fin q)).ev (fun col =>
          Moment.fee (laneTheta q s.k r)
            ((Reentry.guardData (Reentry.routeOf k ∘ a')).g (Reentry.coreWord k w.1) col))) ≤
    CstPhysV2 k q Oe 11 s r / (2 : ℚ) ^ 40 := by
  rw [CstPhysV2_eleven]
  unfold rawCstPhysV2
  rw [if_pos ⟨le_rfl, hr⟩]
  try dsimp only
  have hexp : 40 + 12 * (11 - 11) = 40 := rfl
  rw [hexp, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ 40 ≠ 0)]
  have hmem : w ∈ (Finset.univ : Finset (WitnessV2 k q 11)).filter (validWitnessV2 k q 11 s) :=
    mem_filter_iff.mpr ⟨Finset.mem_univ w, hw⟩
  have hsup :
      ((rhoNN ^ witnessNPend w) *
          (∑ a' ∈ witnessSupport k w, suffixScoreAtV2 k a' (Reentry.coreWord k w.1) 11 r) /
          witnessDen k w : ℚ≥0) ≤
        ((Finset.univ : Finset (WitnessV2 k q 11)).filter (validWitnessV2 k q 11 s)).sup
          (fun w' =>
            (rhoNN ^ witnessNPend w') *
              (∑ a' ∈ witnessSupport k w', suffixScoreAtV2 k a' (Reentry.coreWord k w'.1) 11 r) /
              witnessDen k w') :=
    Finset.le_sup (f := fun w' : WitnessV2 k q 11 =>
      (rhoNN ^ witnessNPend w') *
        (∑ a' ∈ witnessSupport k w', suffixScoreAtV2 k a' (Reentry.coreWord k w'.1) 11 r) /
        witnessDen k w') hmem
  have hsup_q :
      (((rhoNN ^ witnessNPend w) *
          (∑ a' ∈ witnessSupport k w, suffixScoreAtV2 k a' (Reentry.coreWord k w.1) 11 r) /
          witnessDen k w : ℚ≥0) : ℚ) ≤
        ((((Finset.univ : Finset (WitnessV2 k q 11)).filter (validWitnessV2 k q 11 s)).sup
          (fun w' =>
            (rhoNN ^ witnessNPend w') *
              (∑ a' ∈ witnessSupport k w', suffixScoreAtV2 k a' (Reentry.coreWord k w'.1) 11 r) /
              witnessDen k w') : ℚ≥0) : ℚ) :=
    NNRat.coe_le_coe.mpr hsup
  refine le_trans (le_of_eq ?_) hsup_q
  push_cast
  have hsum_eq :
      (∑ a' ∈ witnessSupport k w,
        (Reentry.guardLaw (Fin q)).ev (fun col =>
          Moment.fee (laneTheta q s.k r)
            ((Reentry.guardData (Reentry.routeOf k ∘ a')).g (Reentry.coreWord k w.1) col))) =
      ∑ a' ∈ witnessSupport k w,
        (suffixScoreAtV2 k a' (Reentry.coreWord k w.1) 11 r : ℚ) := by
    refine Finset.sum_congr rfl fun a' ha' => ?_
    rw [suffixScoreAtV2_eleven_coe, kEndV2_eq_k k q s w hw a' ha', max_eq_right]
    exact Finset.sum_nonneg fun col _ =>
      mul_nonneg ((Reentry.guardLaw (Fin q)).pos col)
        (fee_nonneg (laneTheta_nonneg q s.k r) ((Reentry.guardData _).obs _ col))
  rw [hsum_eq]
  try ring

end
end Uniform2754.ChainDetailed.Product
