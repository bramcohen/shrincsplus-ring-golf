import SignLogCapMomentStages2752
import SignLogCapScan2752
import SignLogCapMomentHashCongr2752
import EvaluatedExecuteSplit

/-! # Keygen-Conditioned Coordinate Cylinders and `ordinalCoupleEquiv` (`CERT.3.2.6.C`, Module 1)

Implements §2.1 of `docs/reduction/Carbon3StageCoupling.md`:
* **§1 (`Cyl`, `Unread`, `mergeCyl`, `expect_cyl_factor`, `expect_of_disjoint_cyl_partition`)**:
  exact Fubini factorization of expectations over a coordinate cylinder `Cyl S v`.
* **§2 (`calls_on_calls`, `calls_execute_subset`, `StageTraceCyl`, `domTr`, `fiber_is_cylinder`,
  `stage3_slice_is_cylinder`, `post_setup_subcylinders`)**: proves that under `StageTraceCyl`,
  every nonempty stage fiber (`s = 0, 1, 2`), every fresh-reply slice (`s = 3`), and every
  post-setup sub-cylinder is an exact coordinate cylinder `Cyl S v`.
* **§3 (`ordinalCouple`, `ordinalUncouple`, `ordinalCoupleEquiv`, `expect_ordinal_coupled_le`)**:
  site-indexed adaptive exchange bijection `Equiv.Perm ((Q → BitVec 256) × (I → BitVec 256))`
  that transfers any causal fresh-query schedule on `Q := Unread S_pre` into an independent
  uniform site-ordinal array `I → BitVec 256`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open ShrincsGolfCandidate.Match
open Uniform2752.Digest (Mark History Place)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. Coordinate cylinders and exact Fubini factorization -/

/-- Coordinate cylinder fixing `g` to `v` on `S ⊆ D`. -/
def Cyl {D : Finset Query} (S : Finset D) (v : S → BitVec 256) (g : D → BitVec 256) : Prop :=
  ∀ q : S, g q.val = v q

/-- Complement coordinates outside `S`. -/
abbrev Unread {D : Finset Query} (S : Finset D) : Type := { q : D // q ∉ S }

/-- Merge a fixed assignment `v` on `S` with free answers `z` on `Unread S`. -/
def mergeCyl {D : Finset Query} (S : Finset D) (v : S → BitVec 256)
    (z : Unread S → BitVec 256) : D → BitVec 256 :=
  fun q => if h : q ∈ S then v ⟨q, h⟩ else z ⟨q, h⟩

/-- Equivalence splitting `D → BitVec 256` into `(S → BitVec 256) × (Unread S → BitVec 256)`. -/
def splitCylEquiv {D : Finset Query} (S : Finset D) :
    (D → BitVec 256) ≃ (S → BitVec 256) × (Unread S → BitVec 256) where
  toFun g := (fun q => g q.val, fun q => g q.val)
  invFun p := mergeCyl S p.1 p.2
  left_inv g := by
    funext q
    unfold mergeCyl
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨u, z⟩
    ext q
    · simp [mergeCyl, q.property]
    · simp [mergeCyl, q.property]

theorem cyl_mergeCyl_iff {D : Finset Query} (S : Finset D) (v u : S → BitVec 256)
    (z : Unread S → BitVec 256) :
    Cyl S v (mergeCyl S u z) ↔ u = v := by
  constructor
  · intro h
    funext q
    have hq := h q
    simpa [mergeCyl, q.property] using hq
  · rintro rfl q
    simp [mergeCyl, q.property]

/-- **Lemma 2.1 (`expect_cyl_factor`)**: exact Fubini factorization of an expectation restricted
to a coordinate cylinder `Cyl S v`. -/
theorem expect_cyl_factor {D : Finset Query} (S : Finset D) (v : S → BitVec 256)
    (Φ : (D → BitVec 256) → ℝ) :
    (𝔼 g : D → BitVec 256, if Cyl S v g then Φ g else 0) =
      (𝔼 z : Unread S → BitVec 256, Φ (mergeCyl S v z)) *
        (𝔼 g : D → BitVec 256, if Cyl S v g then (1 : ℝ) else 0) := by
  have h1 :
      (𝔼 g : D → BitVec 256, if Cyl S v g then Φ g else 0) =
      (𝔼 u : S → BitVec 256,
        if u = v then (𝔼 z : Unread S → BitVec 256, Φ (mergeCyl S v z)) else 0) := by
    rw [← ex_equiv (splitCylEquiv S).symm, ex_prod]
    refine Finset.expect_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv
      refine Finset.expect_congr rfl fun z _ => ?_
      simp [splitCylEquiv, cyl_mergeCyl_iff]
    · have h0 : ∀ z : Unread S → BitVec 256,
          (if Cyl S v ((splitCylEquiv S).symm (u, z)) then
            Φ ((splitCylEquiv S).symm (u, z)) else 0) = 0 := fun z => by
        simp [splitCylEquiv, cyl_mergeCyl_iff, huv]
      simp [huv, h0]
  have h2 :
      (𝔼 g : D → BitVec 256, if Cyl S v g then (1 : ℝ) else 0) =
      (𝔼 u : S → BitVec 256, if u = v then (1 : ℝ) else 0) := by
    rw [← ex_equiv (splitCylEquiv S).symm, ex_prod]
    refine Finset.expect_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv
      simp [splitCylEquiv, cyl_mergeCyl_iff]
    · simp [splitCylEquiv, cyl_mergeCyl_iff, huv]
  rw [h1, h2, Finset.mul_expect]
  refine Finset.expect_congr rfl fun u _ => ?_
  by_cases huv : u = v <;> simp [huv]

/-- Sum of cylinder expectations over a disjoint partition of an event `E` indexed by `α`. -/
theorem expect_of_disjoint_cyl_partition {D : Finset Query} {α : Type} [Fintype α]
    (E : (D → BitVec 256) → Prop) (P : α → (D → BitVec 256) → Prop)
    (hpart : ∀ g, E g ↔ ∃ a, P a g)
    (hdisj : ∀ a b g, P a g → P b g → a = b)
    (F : (D → BitVec 256) → ℝ) :
    (𝔼 g : D → BitVec 256, if E g then F g else 0) =
      ∑ a : α, (𝔼 g : D → BitVec 256, if P a g then F g else 0) := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun g _ => ?_
  by_cases hE : E g
  · obtain ⟨a, ha⟩ := (hpart g).mp hE
    rw [if_pos hE, Finset.sum_eq_single a]
    · rw [if_pos ha]
    · intro b _ hba
      rw [if_neg (fun hb => hba (hdisj b a g hb ha))]
    · intro hna
      exact absurd (Finset.mem_univ a) hna
  · rw [if_neg hE]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg (fun ha => hE ((hpart g).mpr ⟨a, ha⟩))]

/-! ## 2. Prefix call invariance, `StageTraceCyl`, and cylinder fiber theorems -/

private theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    Uniform2752.Asked.calls h (f <$> p) = Uniform2752.Asked.calls h p := by
  rw [map_eq_bind_pure_comp, Uniform2752.Asked.calls_bind]
  simp [Function.comp]

section ExecuteReads
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

private theorem scan_calls_query_bind {β : Type} (h : Hash) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec β) :
    Uniform2752.Asked.calls h (HashSpec.query q >>= k) =
      q :: Uniform2752.Asked.calls h (k (h q)) := rfl

/-- After an unfinished prefix, execution appends the calls of the resumed run. -/
theorem calls_execute_split_of_open (image : Image) (h : Hash) :
    ∀ (n : ℕ) (z : MachineState) (b : ℕ),
      (evalWithAnswerFn h (execute image n z)).exit = .unfinished →
      Uniform2752.Asked.calls h (execute image (n + b) z) =
        Uniform2752.Asked.calls h (execute image n z) ++
          Uniform2752.Asked.calls h (execute image b (evalWithAnswerFn h (execute image n z)).state)
  | 0, z, b, _ => by
    rw [Nat.zero_add, evaluated_execute_zero] <;> rfl
  | n + 1, z, b, live => by
    rw [show n + 1 + b = (n + b) + 1 by omega]
    rcases hf : fetch image z with _ | ins
    · rw [evaluated_fetch_none h n hf] at live
      cases live
    rcases Classical.em (ins = .base .ECALL) with ec | ordinary
    · subst ins
      by_cases valid : z.getReg .x5 = 0 ∧ hashArgumentsValid z = true
      · have run := evaluated_hash_step h n hf valid.1 valid.2
        rw [run, Execution.charge_exit] at live
        rw [execute_hash (n + b) hf valid.1 valid.2, run,
          execute_hash n hf valid.1 valid.2]
        simp only [scan_calls_query_bind, calls_map, List.cons_append, Execution.charge_state]
        rw [calls_execute_split_of_open image h n _ b live]
      by_cases halt : z.getReg .x5 = 1#64
      · rw [evaluated_halt h n hf halt] at live
        split at live <;> cases live
      by_cases mode : z.getReg .x5 = 0
      · have bad : hashArgumentsValid z = false := by
          cases answer : hashArgumentsValid z
          · rfl
          · exact absurd ⟨mode, answer⟩ valid
        rw [evaluated_ecall_rejected h n hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h n hf mode halt] at live
      cases live
    rcases hs : ordinaryStep z ins with _ | next
    · rw [evaluated_ordinary_none h n hf ordinary hs] at live
      cases live
    have run := evaluated_ordinary_step h n hf hs
    rw [run, Execution.charge_exit] at live
    rw [execute_ordinary (n + b) hf hs, run, execute_ordinary n hf hs]
    simp only [calls_map, Execution.charge_state]
    exact calls_execute_split_of_open image h n next b live

variable {D : Finset Query} (sk : SecretKey)
  (tree : Sample D → MachineState) (mark : Sample D → Mark)

/-- From a live cut, the installed scan issues its sole query at instruction thirteen. -/
theorem installed_scan_read_at {m : Message} {g : D → BitVec 256} {i : ℕ} {j : Level}
    (live : liveAt SignerLog.sub sk tree mark i (m, g) = some j) :
    let n := cutTime SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i (m, g)
    readBefore SignerLog.sub sk m (n + 12) g = readBefore SignerLog.sub sk m n g ∧
    readBefore SignerLog.sub sk m (n + 13) g =
      readBefore SignerLog.sub sk m n g ++ [scanQuery SignerLog.sub sk i (m, g)] ∧
    runOpen SignerLog.sub sk (m, g) (n + 12) := by
  intro n
  let x : Sample D := (m, g)
  let z := entryOf SignerLog.sub sk x
  let image := SignerLog.sub.image .sign
  have openCut : runOpen SignerLog.sub sk x n :=
    (trace_cut_ready SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i x j live).2.1
  have atCut := fsAt_scanAt SignerLog.sub sk tree mark live
  have packet := LogCap.call atCut
  have splitRead (b : ℕ) :
      readBefore SignerLog.sub sk m (n + b) g = readBefore SignerLog.sub sk m n g ++
        Uniform2752.Asked.calls (hashOf x) (execute image b (runState SignerLog.sub sk x n)) :=
    calls_execute_split_of_open image (hashOf x) n z b openCut
  refine ⟨?_, ?_, ?_⟩
  · rw [splitRead]
    have empty : Uniform2752.Asked.calls (hashOf x)
        (execute image (0 + 12) (runState SignerLog.sub sk x n)) = [] := by
      rw [packet.prep.execute 0, calls_map] <;> rfl
    rw [empty, List.append_nil]
  · rw [splitRead]
    have step : Uniform2752.Asked.calls (hashOf x)
        (execute image (1 + 12) (runState SignerLog.sub sk x n)) =
        [scanQuery SignerLog.sub sk i x] := by
      rw [packet.prep.execute 1, calls_map,
        execute_hash 0 packet.atHash.op packet.atHash.mode packet.atHash.valid,
        scan_calls_query_bind, calls_map, packet.atHash.input] <;> rfl
    rw [step]
  · change (evalWithAnswerFn (hashOf x) (execute image (n + 12) z)).exit = .unfinished
    rw [evaluated_execute_split]
    simp only [resume, show (evalWithAnswerFn (hashOf x) (execute image n z)).exit =
      .unfinished from openCut, if_true, Execution.charge_exit]
    change (evalWithAnswerFn (hashOf x)
      (execute image (0 + 12) (runState SignerLog.sub sk x n))).exit = .unfinished
    rw [packet.prep.execute 0, evalWithAnswerFn_map, evaluated_execute_zero] <;> rfl

/-- When the installed run terminates within the budget, the scan read fits in that budget. -/
theorem installed_scan_read_fits {m : Message} {g : D → BitVec 256} {i : ℕ} {j : Level}
    (live : liveAt SignerLog.sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen SignerLog.sub sk (m, g) CYCLE_LIMIT) :
    cutTime SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i (m, g) + 13 ≤ CYCLE_LIMIT := by
  let n := cutTime SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i (m, g)
  change n + 13 ≤ CYCLE_LIMIT
  have open12 : runOpen SignerLog.sub sk (m, g) (n + 12) :=
    (installed_scan_read_at sk tree mark live).2.2
  by_contra exceeds
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show CYCLE_LIMIT ≤ n + 12 by omega)
  have stable : runAt SignerLog.sub sk (m, g) (n + 12) =
      runAt SignerLog.sub sk (m, g) CYCLE_LIMIT := by
    rw [hb]
    unfold runAt
    rw [evaluated_execute_split]
    exact resume_of_ne _ _ terminal
  exact terminal (by rw [runOpen, ← stable]; exact open12)

/-- The installed scan-read checkpoint, clipped for tables with no live witness. -/
def installedScanTime (m : Message) (i : ℕ) (g : D → BitVec 256) : Fin (CYCLE_LIMIT + 1) :=
  ⟨min CYCLE_LIMIT (cutTime SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i (m, g) + 13),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem installed_scan_time_eq {m : Message} {g : D → BitVec 256} {i : ℕ} {j : Level}
    (live : liveAt SignerLog.sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen SignerLog.sub sk (m, g) CYCLE_LIMIT) :
    (installedScanTime sk tree mark m i g).val =
      cutTime SignerLog.sub sk (readyOf SignerLog.sub sk tree mark) i (m, g) + 13 :=
  Nat.min_eq_right (installed_scan_read_fits sk tree mark live terminal)

theorem installed_scan_time_reads {m : Message} {g : D → BitVec 256} {i : ℕ} {j : Level}
    (live : liveAt SignerLog.sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen SignerLog.sub sk (m, g) CYCLE_LIMIT) :
    scanQuery SignerLog.sub sk i (m, g) ∈
      readBefore SignerLog.sub sk m (installedScanTime sk tree mark m i g).val g := by
  rw [installed_scan_time_eq sk tree mark live terminal,
    (installed_scan_read_at sk tree mark live).2.1] <;> simp

#print axioms calls_execute_split_of_open
#print axioms installed_scan_read_at
#print axioms installed_scan_read_fits
#print axioms installed_scan_time_eq
#print axioms installed_scan_time_reads
end ExecuteReads

/-- Calls of an `a`-step execution are a subset of calls of an `(a + b)`-step execution. -/
theorem calls_execute_subset (image : ShrincsGolf.Riscv.Image) (h : Hash) :
    ∀ (a : ℕ) (st : MachineState) (b : ℕ) (q : Query),
      q ∈ Uniform2752.Asked.calls h (Riscv.execute image a st) →
      q ∈ Uniform2752.Asked.calls h (Riscv.execute image (a + b) st) := by
  intro a
  induction a with
  | zero =>
    intro st b q hq
    simp [Riscv.execute] at hq
  | succ n ih =>
    intro st b q hq
    rw [show n + 1 + b = (n + b) + 1 by omega]
    rcases hf : ShrincsGolf.Riscv.fetch image st with _ | inst
    · simp [Riscv.execute, hf] at hq
    · rcases Classical.em (inst = .base .ECALL) with hE | hE
      · subst hE
        by_cases h0 : st.getReg .x5 = 0 ∧ ShrincsGolf.Riscv.hashArgumentsValid st = true
        · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.execute_hash n hf h0.1 h0.2] at hq
          rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.execute_hash (n + b) hf h0.1 h0.2]
          simp only [Uniform2752.Asked.calls_bind, calls_map] at hq ⊢
          rcases List.mem_append.mp hq with hhead | htail
          · exact List.mem_append_left _ hhead
          · exact List.mem_append_right _ (ih _ b q htail)
        · by_cases h1 : st.getReg .x5 = 1#64
          · simp [Riscv.execute, hf, h0, h1] at hq
          · simp [Riscv.execute, hf, h0, h1] at hq
      · rcases hs : ShrincsGolf.Riscv.ordinaryStep st inst with _ | t
        · cases inst with
          | base j =>
            cases j <;> first | exact absurd rfl hE | simp [Riscv.execute, hf, hs] at hq
          | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs] at hq
          | sraiw rd rs sh => simp [Riscv.execute, hf, hs] at hq
        · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.execute_ordinary n hf hs, calls_map] at hq
          rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.execute_ordinary (n + b) hf hs, calls_map]
          exact ih t b q hq

theorem readBefore_subset_of_le {D : Finset Query} (s : Submission) (sk : SecretKey)
    (m : Message) {a b : ℕ} (hab : a ≤ b) (g : D → BitVec 256) :
    ∀ q ∈ readBefore s sk m a g, q ∈ readBefore s sk m b g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  intro q hq
  exact calls_execute_subset (s.image .sign) (hashOf (m, g)) a (entryOf s sk (m, g)) c q hq

/-- Domain of a partial transcript `tr : Tr D`. -/
def domTr {D : Finset Query} (tr : Tr D) : Finset D :=
  Finset.univ.filter fun q => (tr q).isSome

theorem mem_domTr_transcriptBefore {D : Finset Query} (s : Submission) (sk : SecretKey)
    (m : Message) (n : ℕ) (g : D → BitVec 256) (q : D) :
    q ∈ domTr (transcriptBefore s sk m n g) ↔ (q : Query) ∈ readBefore s sk m n g := by
  unfold domTr transcriptBefore
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (q : Query) ∈ readBefore s sk m n g <;> simp [h]

theorem mem_domTr_transcript {D : Finset Query} (s : Submission) (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (i : ℕ) (g : D → BitVec 256) (q : D) :
    q ∈ domTr (transcript s sk tree mark top i (m, g)) ↔
      (q : Query) ∈ readAt s sk tree mark i (m, g) ∨ (q : Query) ∈ keyRead top (m, g) := by
  unfold domTr transcript
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (q : Query) ∈ readAt s sk tree mark i (m, g) ∨ (q : Query) ∈ keyRead top (m, g) <;>
    simp [h]

/-- Agreement on `domTr (keyView top (m, g₁))` fixes `keyRead` and `keyView` (`keyedView`),
automatically discharging `hkey_const` for `keyedView fTree top` and `keyedView fMark top`. -/
theorem keyView_eq_of_cyl {D : Finset Query} {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (g₁ g₂ : D → BitVec 256)
    (hcyl : Cyl (domTr (keyView top (m, g₁))) (fun q => g₁ q.val) g₂) :
    keyRead top (m, g₂) = keyRead top (m, g₁) ∧ keyView top (m, g₂) = keyView top (m, g₁) := by
  have hagreeD : ∀ q : D, (q : Query) ∈ keyRead top (m, g₁) → g₂ q = g₁ q := by
    intro q hq
    have hmem : q ∈ domTr (keyView top (m, g₁)) := by
      unfold domTr keyView
      simp [hq]
    exact hcyl ⟨q, hmem⟩
  have hagree : ∀ q ∈ Uniform2752.Asked.calls (hashOf (m, g₁)) top,
      hashOf (m, g₂) q = hashOf (m, g₁) q := by
    intro q hq
    by_cases hD : q ∈ D
    · simp only [hashOf, extend, dif_pos hD, hagreeD ⟨q, hD⟩ hq]
    · simp only [hashOf, extend, dif_neg hD]
  have hkr : keyRead top (m, g₂) = keyRead top (m, g₁) :=
    calls_on_calls (hashOf (m, g₁)) (hashOf (m, g₂)) top hagree
  refine ⟨hkr, ?_⟩
  funext q
  unfold keyView
  rw [hkr]
  by_cases hq : (q : Query) ∈ keyRead top (m, g₁)
  · rw [if_pos hq, if_pos hq, hagreeD q hq]
  · rw [if_neg hq, if_neg hq]

/-- Agreement on `readBefore s sk m n g₁` fixes both `runAt` and `readBefore` at every `k ≤ n`. -/
theorem runAt_and_readBefore_eq_of_agree {D : Finset Query} (s : Submission) (sk : SecretKey)
    (m : Message) {n : ℕ} {g₁ g₂ : D → BitVec 256}
    (hcov : ∀ q ∈ readBefore s sk m n g₁, q ∈ D)
    (hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m n g₁ → g₂ q = g₁ q)
    {k : ℕ} (hk : k ≤ n) :
    runAt s sk (m, g₂) k = runAt s sk (m, g₁) k ∧
    readBefore s sk m k g₂ = readBefore s sk m k g₁ := by
  have hhash : ∀ q ∈ Uniform2752.Asked.calls (hashOf (m, g₁))
      (Riscv.execute (s.image .sign) k (entryOf s sk (m, g₁))),
      hashOf (m, g₂) q = hashOf (m, g₁) q := by
    intro q hq
    have hqn : q ∈ readBefore s sk m n g₁ := readBefore_subset_of_le s sk m hk g₁ q hq
    have hqD : q ∈ D := hcov q hqn
    simp only [hashOf, extend, dif_pos hqD, hagree ⟨q, hqD⟩ hqn]
  have hentry : entryOf s sk (m, g₂) = entryOf s sk (m, g₁) := rfl
  constructor
  · unfold runAt
    exact Uniform2752.Asked.eval_on_calls (hashOf (m, g₁)) (hashOf (m, g₂)) _ hhash
  · unfold readBefore
    rw [hentry]
    exact calls_on_calls (hashOf (m, g₁)) (hashOf (m, g₂)) _ hhash

variable {D : Finset Query}
variable (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
  (mark : Sample D → Mark)

/-- Keygen-conditioned coordinate-cylinder and stopping-time trace invariants (`Carbon3StageCoupling.md`
§2.1.2). Parameterized over `(S_key, v_key, tree₀, mark₀)` until `opus-d1`'s keyed `kread`/`keyView`
`TraceData` lands. -/
structure StageTraceCyl {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ) (j : Level)
    (S_key : Finset D) (v_key : S_key → BitVec 256)
    (tree₀ : MachineState) (mark₀ : Mark) (st : StageTimes D)
    (succ3 succ2 succ1 : (D → BitVec 256) → Prop) : Prop where
  hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D
  hkey_read : ∀ g₁ g₂, Cyl S_key v_key g₁ → Cyl S_key v_key g₂ →
    keyRead top (m, g₁) = keyRead top (m, g₂) ∧
    (∀ q : D, (q : Query) ∈ keyRead top (m, g₁) → q ∈ S_key)
  hkey_const : ∀ g, Cyl S_key v_key g → tree (m, g) = tree₀ ∧ mark (m, g) = mark₀
  hseed_seen : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    let seed := SaltWire.seed (entryOf s sk (m, g))
    seed ∉ D ∨ seed ∈ readAt s sk tree mark i (m, g) ∨ seed ∈ keyRead top (m, g)
  hscan_in_tScan : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    scanQuery s sk i (m, g) ∈ readBefore s sk m (st.tScan g).val g
  hscan_time : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    (st.tScan g).val = cutTime s sk (readyOf s sk tree mark) i (m, g) + 13
  hht2_time : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    st.tHT2 g = lowerStageStopTime s sk tree mark m i j.val 2 (st.tScan g) g
  hht1_time : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    st.tHT1 g = lowerStageStopTime s sk tree mark m i j.val 1 (st.tHT2 g) g
  hht0_time : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    st.tHT0 g = lowerStageStopTime s sk tree mark m i j.val 0 (st.tHT1 g) g
  hsucc3 : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    (succ3 g ↔ lowerStageSuccess s sk tree mark m i j.val 2 (st.tHT2 g) g)
  hsucc2 : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    (succ2 g ↔ lowerStageSuccess s sk tree mark m i j.val 1 (st.tHT1 g) g)
  hsucc1 : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    (succ1 g ↔ lowerStageSuccess s sk tree mark m i j.val 0 (st.tHT0 g) g)

/-- The installed scan and lower-stage clocks followed by a supplied Owner boundary. -/
def installedStageTimes (m : Message) (i j : ℕ)
    (ownerAfter : Fin (CYCLE_LIMIT + 1) → (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (ownerMono : ∀ (start : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256),
      start.val ≤ (ownerAfter start g).val) : StageTimes D :=
  let scan := installedScanTime sk tree mark m i
  let ht2 := fun g => lowerStageStopTime SignerLog.sub sk tree mark m i j 2 (scan g) g
  let ht1 := fun g => lowerStageStopTime SignerLog.sub sk tree mark m i j 1 (ht2 g) g
  let ht0 := fun g => lowerStageStopTime SignerLog.sub sk tree mark m i j 0 (ht1 g) g
  { tScan := scan
    tHT2 := ht2
    tHT1 := ht1
    tHT0 := ht0
    tOwn := fun g => ownerAfter (ht0 g) g
    mono1 := fun g => lower_stage_stop_ge SignerLog.sub sk tree mark m i j 2 (scan g) g
    mono2 := fun g => lower_stage_stop_ge SignerLog.sub sk tree mark m i j 1 (ht2 g) g
    mono3 := fun g => lower_stage_stop_ge SignerLog.sub sk tree mark m i j 0 (ht1 g) g
    mono4 := fun g => ownerMono (ht0 g) g }

/-- Conditional cylinder trace for the installed lower stages on a reference key view. -/
theorem installed_stage_trace_cyl {α : Type} (top : OracleComp HashSpec α)
    (tree0 : Message → Tr D → MachineState) (mark0 : Message → Tr D → Mark)
    (m : Message) (i : ℕ) (j : Level) (reference : D → BitVec 256)
    (ownerAfter : Fin (CYCLE_LIMIT + 1) → (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (ownerMono : ∀ (start : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256),
      start.val ≤ (ownerAfter start g).val)
    (covered : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore SignerLog.sub sk m n g, q ∈ D)
    (terminal : ∀ g : D → BitVec 256, ¬ runOpen SignerLog.sub sk (m, g) CYCLE_LIMIT)
    (seedSeen : ∀ g, liveAt SignerLog.sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) =
      some j →
      let seed := SaltWire.seed (entryOf SignerLog.sub sk (m, g))
      seed ∉ D ∨ seed ∈ readAt SignerLog.sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) ∨
        seed ∈ keyRead top (m, g)) :
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let sites := domTr (keyView top (m, reference))
    let st := installedStageTimes sk tree mark m i j.val ownerAfter ownerMono
    StageTraceCyl SignerLog.sub sk tree mark top m i j sites (fun q => reference q.val)
      (tree (m, reference)) (mark (m, reference)) st
      (fun g => lowerStageSuccess SignerLog.sub sk tree mark m i j.val 2 (st.tHT2 g) g)
      (fun g => lowerStageSuccess SignerLog.sub sk tree mark m i j.val 1 (st.tHT1 g) g)
      (fun g => lowerStageSuccess SignerLog.sub sk tree mark m i j.val 0 (st.tHT0 g) g) := by
  intro tree mark sites st
  refine
    { hcov := covered
      hkey_read := ?_
      hkey_const := ?_
      hseed_seen := fun g _ live => seedSeen g live
      hscan_in_tScan := fun g _ live => installed_scan_time_reads sk tree mark live (terminal g)
      hscan_time := fun g _ live => installed_scan_time_eq sk tree mark live (terminal g)
      hht2_time := fun _ _ _ => rfl
      hht1_time := fun _ _ _ => rfl
      hht0_time := fun _ _ _ => rfl
      hsucc3 := fun _ _ _ => Iff.rfl
      hsucc2 := fun _ _ _ => Iff.rfl
      hsucc1 := fun _ _ _ => Iff.rfl }
  · intro g₁ g₂ key1 key2
    have read1 := (keyView_eq_of_cyl top m reference g₁ key1).1
    have read2 := (keyView_eq_of_cyl top m reference g₂ key2).1
    refine ⟨read1.trans read2.symm, fun q present => ?_⟩
    rw [read1] at present
    change q ∈ domTr (keyView top (m, reference))
    simp [domTr, keyView, present]
  · intro g key
    have view := (keyView_eq_of_cyl top m reference g key).2
    exact ⟨congrArg (tree0 m) view, congrArg (mark0 m) view⟩

#print axioms installed_stage_trace_cyl

private theorem readyOf_local {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {n : ℕ} {g₁ g₂ : D → BitVec 256} (hk1 : Cyl S_key v_key g₁) (hk2 : Cyl S_key v_key g₂)
    (seed : @Eq (BitVec 256) (hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁))))
      (hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁)))))
    (hrun : runAt s sk (m, g₁) n = runAt s sk (m, g₂) n) (k l : ℕ) :
    readyOf s sk tree mark (m, g₁) k l (runState s sk (m, g₁) n) ↔
      readyOf s sk tree mark (m, g₂) k l (runState s sk (m, g₂) n) := by
  have state : runState s sk (m, g₁) n = runState s sk (m, g₂) n :=
    congrArg Riscv.Execution.state hrun
  obtain ⟨tree1, mark1⟩ := H.hkey_const g₁ hk1
  obtain ⟨tree2, mark2⟩ := H.hkey_const g₂ hk2
  simp only [readyOf, LogCap.Ready, entryOf, tree1, tree2, mark1, mark2, state]
  exact exists_congr fun _ => ⟨scanAt_congr seed, scanAt_congr seed.symm⟩

private theorem cuts_agree_of_runAt {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {N : ℕ} {g₁ g₂ : D → BitVec 256}
    (hk1 : Cyl S_key v_key g₁) (hk2 : Cyl S_key v_key g₂)
    (hrun : ∀ n ≤ N, runAt s sk (m, g₂) n = runAt s sk (m, g₁) n)
    (hread : ∀ n ≤ N, readBefore s sk m n g₂ = readBefore s sk m n g₁)
    (hagree_N : ∀ (q : D), (q : Query) ∈ readBefore s sk m N g₁ → g₂ q = g₁ q)
    (hlive1 : liveAt s sk tree mark i (m, g₁) = some j)
    (hcut_le : cutTime s sk (readyOf s sk tree mark) i (m, g₁) ≤ N) :
    cutTime s sk (readyOf s sk tree mark) i (m, g₂) =
      cutTime s sk (readyOf s sk tree mark) i (m, g₁) ∧
    liveAt s sk tree mark i (m, g₂) = some j ∧
    transcript s sk tree mark top i (m, g₂) = transcript s sk tree mark top i (m, g₁) ∧
    fsAt s sk tree mark i (m, g₂) = fsAt s sk tree mark i (m, g₁) ∧
    scanQuery s sk i (m, g₂) = scanQuery s sk i (m, g₁) ∧
    @Eq (BitVec 256) (hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁))))
      (hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁)))) := by
  let q := SaltWire.seed (entryOf s sk (m, g₁))
  obtain ⟨hkr_eq, hkr_sub⟩ := H.hkey_read g₁ g₂ hk1 hk2
  have seed : @Eq (BitVec 256) (hashOf (m, g₁) q) (hashOf (m, g₂) q) := by
    rcases H.hseed_seen g₁ hk1 hlive1 with outside | seen | keyed
    · rw [hashOf_out outside, hashOf_out outside]
    · have hmem : q ∈ readBefore s sk m N g₁ :=
        readBefore_subset_of_le s sk m hcut_le g₁ q seen
      by_cases inside : q ∈ D
      · simpa only [hashOf, extend, dif_pos inside] using (hagree_N ⟨q, inside⟩ hmem).symm
      · rw [hashOf_out inside, hashOf_out inside]
    · by_cases inside : q ∈ D
      · have keyMember : (⟨q, inside⟩ : D) ∈ S_key := hkr_sub ⟨q, inside⟩ keyed
        simpa only [hashOf, extend, dif_pos inside] using
          (hk1 ⟨⟨q, inside⟩, keyMember⟩).trans (hk2 ⟨⟨q, inside⟩, keyMember⟩).symm
      · rw [hashOf_out inside, hashOf_out inside]
  have hcut_eq : ∀ k ≤ i, ∀ n_k j_k,
      Cuts.cutAt (readyOf s sk tree mark (m, g₁)) (runOpen s sk (m, g₁))
        (runState s sk (m, g₁)) CYCLE_LIMIT k = some (n_k, j_k) →
      n_k ≤ N →
      Cuts.cutAt (readyOf s sk tree mark (m, g₂)) (runOpen s sk (m, g₂))
        (runState s sk (m, g₂)) CYCLE_LIMIT k = some (n_k, j_k) := by
    intro k
    induction k with
    | zero =>
      intro h0 n₀ j₀ hc hn₀
      unfold Cuts.cutAt at hc ⊢
      split at hc
      · rename_i h1
        cases hc
        have hspec := Nat.find_spec h1
        have hmin : ∀ r < Nat.find h1, ¬ (r < CYCLE_LIMIT ∧ runOpen s sk (m, g₁) r ∧
            readyOf s sk tree mark (m, g₁) 0 0 (runState s sk (m, g₁) r)) :=
          fun r hr => Nat.find_min h1 hr
        have h2 : ∃ r, r < CYCLE_LIMIT ∧ runOpen s sk (m, g₂) r ∧
            readyOf s sk tree mark (m, g₂) 0 0 (runState s sk (m, g₂) r) := by
          refine ⟨Nat.find h1, hspec.1, ?_, ?_⟩
          · unfold runOpen; rw [hrun _ hn₀]; exact hspec.2.1
          · exact (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn₀).symm 0 0).mp hspec.2.2
        rw [dif_pos h2]
        have hfind : Nat.find h2 = Nat.find h1 := by
          apply le_antisymm
          · exact Nat.find_min' h2 ⟨hspec.1,
              by unfold runOpen; rw [hrun _ hn₀]; exact hspec.2.1,
              (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn₀).symm 0 0).mp hspec.2.2⟩
          · by_contra hlt
            push_neg at hlt
            have hs2 := Nat.find_spec h2
            have hrN : Nat.find h2 ≤ N := hlt.le.trans hn₀
            have hr1 : Nat.find h2 < CYCLE_LIMIT ∧ runOpen s sk (m, g₁) (Nat.find h2) ∧
                readyOf s sk tree mark (m, g₁) 0 0 (runState s sk (m, g₁) (Nat.find h2)) :=
              ⟨hs2.1,
               by unfold runOpen at hs2 ⊢; rw [← hrun _ hrN]; exact hs2.2.1,
               (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hrN).symm 0 0).mpr hs2.2.2⟩
            exact hmin _ hlt hr1
        rw [hfind]
      · cases hc
    | succ k ih =>
      intro hk n' j' hc hn'
      unfold Cuts.cutAt at hc ⊢
      cases hc_prev : Cuts.cutAt (readyOf s sk tree mark (m, g₁)) (runOpen s sk (m, g₁))
          (runState s sk (m, g₁)) CYCLE_LIMIT k with
      | none => rw [hc_prev] at hc; cases hc
      | some p =>
        rcases p with ⟨n_prev, j_prev⟩
        rw [hc_prev] at hc
        simp only at hc
        split at hc
        · rename_i h1
          cases hc
          have hspec := Nat.find_spec h1
          have hn_prev_le : n_prev ≤ N := hspec.1.le.trans hn'
          have hc_prev2 := ih (Nat.le_of_succ_le hk) n_prev j_prev hc_prev hn_prev_le
          rw [hc_prev2]
          simp only
          have h2 : ∃ r, n_prev < r ∧ r < CYCLE_LIMIT ∧ runOpen s sk (m, g₂) r ∧
              (readyOf s sk tree mark (m, g₂) (k + 1) j_prev (runState s sk (m, g₂) r) ∨
               readyOf s sk tree mark (m, g₂) (k + 1) (j_prev + 1) (runState s sk (m, g₂) r)) := by
            refine ⟨Nat.find h1, hspec.1, hspec.2.1, ?_, ?_⟩
            · unfold runOpen; rw [hrun _ hn']; exact hspec.2.2.1
            · rcases hspec.2.2.2 with hl | hr
              · exact Or.inl ((readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn').symm (k + 1) j_prev).mp hl)
              · exact Or.inr ((readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn').symm (k + 1) (j_prev + 1)).mp hr)
          rw [dif_pos h2]
          have hfind : Nat.find h2 = Nat.find h1 := by
            apply le_antisymm
            · exact Nat.find_min' h2 ⟨hspec.1, hspec.2.1,
                by unfold runOpen; rw [hrun _ hn']; exact hspec.2.2.1,
                hspec.2.2.2.imp
                  (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn').symm (k + 1) j_prev).mp
                  (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn').symm (k + 1) (j_prev + 1)).mp⟩
            · by_contra hlt
              push_neg at hlt
              have hs2 := Nat.find_spec h2
              have hrN : Nat.find h2 ≤ N := hlt.le.trans hn'
              exact Nat.find_min h1 hlt ⟨hs2.1, hs2.2.1,
                by unfold runOpen at hs2 ⊢; rw [← hrun _ hrN]; exact hs2.2.2.1,
                hs2.2.2.2.imp
                  (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hrN).symm (k + 1) j_prev).mpr
                  (readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hrN).symm (k + 1) (j_prev + 1)).mpr⟩
          rw [hfind]
          have hiff := readyOf_local s sk tree mark H hk1 hk2 seed (hrun _ hn').symm (k + 1) j_prev
          by_cases hj : readyOf s sk tree mark (m, g₁) (k + 1) j_prev
              (runState s sk (m, g₁) (Nat.find h1))
          · rw [if_pos hj, if_pos (hiff.mp hj)]
          · rw [if_neg hj, if_neg (fun h => hj (hiff.mpr h))]
        · cases hc
  have hlive_all : ∀ k ≤ i, ∃ j_k, liveAt s sk tree mark k (m, g₁) = some j_k := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => exact ⟨j, hlive1⟩
    | succ d ih =>
      obtain ⟨j', hj'⟩ := ih (by omega)
      unfold liveAt segmentLive at hj'
      cases hprev : segmentLive (live0 s sk (readyOf s sk tree mark))
          (nextLive s sk (readyOf s sk tree mark)) (k + d) (m, g₁) with
      | none => rw [hprev] at hj'; cases hj'
      | some jprev => exact ⟨jprev, hprev⟩
  have hcut_mono_k : ∀ k ≤ i,
      cutTime s sk (readyOf s sk tree mark) k (m, g₁) ≤
        cutTime s sk (readyOf s sk tree mark) i (m, g₁) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h1 := ih (by omega)
      obtain ⟨ja, hja⟩ := hlive_all (k + d) (by omega)
      obtain ⟨jb, hjb⟩ := hlive_all (k + d + 1) (by omega)
      obtain ⟨na, hca, hta, _⟩ := Cuts.status_some (Cuts.segment_status (L := CYCLE_LIMIT)
        (readyOf s sk tree mark) (runOpen s sk) (runState s sk) (m, g₁) (k + d) ja hja)
      obtain ⟨nb, hcb, htb, _⟩ := Cuts.status_some (Cuts.segment_status (L := CYCLE_LIMIT)
        (readyOf s sk tree mark) (runOpen s sk) (runState s sk) (m, g₁) (k + d + 1) jb hjb)
      have hlt : na < nb := Cuts.cutAt_succ hca hcb
      have hstep : cutTime s sk (readyOf s sk tree mark) (k + d) (m, g₁) ≤
          cutTime s sk (readyOf s sk tree mark) (k + d + 1) (m, g₁) := by
        unfold cutTime; rw [hta, htb]; exact hlt.le
      exact h1.trans (by omega)
  have hlive_eq : ∀ k ≤ i, liveAt s sk tree mark k (m, g₂) = liveAt s sk tree mark k (m, g₁) := by
    intro k
    induction k with
    | zero =>
      intro h0
      obtain ⟨j₀, hj₀⟩ := hlive_all 0 h0
      obtain ⟨n₀, hc₀, ht₀, _⟩ := Cuts.status_some (Cuts.segment_status (L := CYCLE_LIMIT)
        (readyOf s sk tree mark) (runOpen s sk) (runState s sk) (m, g₁) 0 j₀ hj₀)
      have hn₀ : n₀ ≤ N := by
        have := hcut_mono_k 0 h0
        unfold cutTime at this; rw [ht₀] at this
        exact this.trans hcut_le
      have hc₀2 := hcut_eq 0 h0 n₀ j₀.val hc₀ hn₀
      unfold liveAt segmentLive live0 Cuts.status
      rw [hc₀2, hc₀]
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨jk, hjk⟩ := hlive_all k (Nat.le_of_succ_le hk)
      obtain ⟨jk1, hjk1⟩ := hlive_all (k + 1) hk
      obtain ⟨nk1, hck1, htk1, _⟩ := Cuts.status_some (Cuts.segment_status (L := CYCLE_LIMIT)
        (readyOf s sk tree mark) (runOpen s sk) (runState s sk) (m, g₁) (k + 1) jk1 hjk1)
      have hnk1 : nk1 ≤ N := by
        have := hcut_mono_k (k + 1) hk
        unfold cutTime at this; rw [htk1] at this
        exact this.trans hcut_le
      have hck12 := hcut_eq (k + 1) hk nk1 jk1.val hck1 hnk1
      unfold liveAt segmentLive
      rw [hprev]
      change (match liveAt s sk tree mark k (m, g₁) with
        | none => none
        | some l => nextLive s sk (readyOf s sk tree mark) k (m, g₂) l) =
        (match liveAt s sk tree mark k (m, g₁) with
        | none => none
        | some l => nextLive s sk (readyOf s sk tree mark) k (m, g₁) l)
      rw [hjk]
      unfold nextLive Cuts.status
      rw [hck12, hck1]
  obtain ⟨ni, hci, hti, _⟩ := Cuts.status_some (Cuts.segment_status (L := CYCLE_LIMIT)
    (readyOf s sk tree mark) (runOpen s sk) (runState s sk) (m, g₁) i j hlive1)
  have hni : ni ≤ N := by unfold cutTime at hcut_le; rw [hti] at hcut_le; exact hcut_le
  have hci2 := hcut_eq i le_rfl ni j.val hci hni
  have hcutTime_eq : cutTime s sk (readyOf s sk tree mark) i (m, g₂) =
      cutTime s sk (readyOf s sk tree mark) i (m, g₁) := by
    unfold cutTime Cuts.time
    rw [hci2, hci]
  have hlive_i : liveAt s sk tree mark i (m, g₂) = some j := (hlive_eq i le_rfl).trans hlive1
  have hread_i : readAt s sk tree mark i (m, g₂) = readAt s sk tree mark i (m, g₁) := by
    unfold readAt
    rw [hcutTime_eq]
    exact hread _ hcut_le
  have htr_i : transcript s sk tree mark top i (m, g₂) = transcript s sk tree mark top i (m, g₁) := by
    funext q
    unfold transcript
    rw [hread_i, ← hkr_eq]
    by_cases hq : (q : Query) ∈ readAt s sk tree mark i (m, g₁) ∨ (q : Query) ∈ keyRead top (m, g₁)
    · rw [if_pos hq, if_pos hq]
      rcases hq with hqr | hqk
      · have hqN : (q : Query) ∈ readBefore s sk m N g₁ :=
          readBefore_subset_of_le s sk m hcut_le g₁ q hqr
        exact congrArg some (hagree_N q hqN)
      · have hqS : q ∈ S_key := hkr_sub q hqk
        exact congrArg some ((hk2 ⟨q, hqS⟩).trans (hk1 ⟨q, hqS⟩).symm)
    · rw [if_neg hq, if_neg hq]
  have hfs_i : fsAt s sk tree mark i (m, g₂) = fsAt s sk tree mark i (m, g₁) := by
    have seedFn : seedHash s sk (m, g₂) = seedHash s sk (m, g₁) :=
      funext fun _ => seed.symm
    have state : cutState s sk tree mark i (m, g₂) = cutState s sk tree mark i (m, g₁) := by
      unfold cutState
      rw [hcutTime_eq]
      exact congrArg Riscv.Execution.state (hrun _ hcut_le)
    obtain ⟨tree1, mark1⟩ := H.hkey_const g₁ hk1
    obtain ⟨tree2, mark2⟩ := H.hkey_const g₂ hk2
    simp only [fsAt, hlive_i, hlive1, seedFn, state, tree1, tree2, mark1, mark2, entryOf]
  have scan : scanQuery s sk i (m, g₂) = scanQuery s sk i (m, g₁) := by
    change SaltWire.index (entryOf s sk (m, g₁)) (hashOf (m, g₂)) i =
      SaltWire.index (entryOf s sk (m, g₁)) (hashOf (m, g₁)) i
    unfold SaltWire.index
    rw [show hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁))) =
      hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁))) from seed.symm]
  exact ⟨hcutTime_eq, hlive_i, htr_i, hfs_i, scan, seed.symm⟩

private theorem scan_reply_agrees_of_prefix {m : Message} {i N : ℕ} {g₁ g₂ : D → BitVec 256}
    (hcov : ∀ q ∈ readBefore s sk m N g₁, q ∈ D)
    (agree : ∀ (q : D), (q : Query) ∈ readBefore s sk m N g₁ → g₂ q = g₁ q)
    (seen : scanQuery s sk i (m, g₁) ∈ readBefore s sk m N g₁)
    (scan : scanQuery s sk i (m, g₂) = scanQuery s sk i (m, g₁)) :
    @Eq (BitVec 256) (hashOf (m, g₂) (scanQuery s sk i (m, g₂)))
      (hashOf (m, g₁) (scanQuery s sk i (m, g₁))) := by
  rw [scan]
  have inside : scanQuery s sk i (m, g₁) ∈ D := hcov _ seen
  simp only [hashOf, extend, dif_pos inside, agree ⟨_, inside⟩ seen]

private theorem lower_endpoints_agree {m : Message} {i j : ℕ} {layer : Fin 3}
    {g₁ g₂ : D → BitVec 256} {start₁ start₂ stop₁ stop₂ : Fin (CYCLE_LIMIT + 1)}
    (start : start₂ = start₁)
    (reference : stop₁ = lowerStageStopTime s sk tree mark m i j layer start₁ g₁)
    (other : stop₂ = lowerStageStopTime s sk tree mark m i j layer start₂ g₂)
    (sameTree : tree (m, g₁) = tree (m, g₂))
    (sameMark : mark (m, g₁) = mark (m, g₂))
    (seed : @Eq (BitVec 256) (hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁))))
      (hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁)))))
    (scan : @Eq (BitVec 256) (hashOf (m, g₁) (scanQuery s sk i (m, g₁)))
      (hashOf (m, g₂) (scanQuery s sk i (m, g₂))))
    (replay : ∀ n ≤ stop₁.val, runAt s sk (m, g₁) n = runAt s sk (m, g₂) n) :
    stop₂ = stop₁ := by
  rw [other, reference, start]
  apply lower_stage_stop_eq_of_prefix s sk tree mark sameTree sameMark seed scan
  intro n hn
  apply replay n
  rwa [reference]

/-- **Theorem 2.2(1) — Stage 2 (`fiber_is_cylinder_2`)**: every nonempty post-HT2 fiber
`F₂ = { g | Cyl S_key v_key g ∧ E₂' g }` is an exact coordinate cylinder `Cyl S₂ v₂`. -/
theorem fiber_is_cylinder_2 {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {c : Tr D} {w : Width} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {d₂ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Tr D × Tr D}
    {g_star : D → BitVec 256}
    (hstar : Cyl S_key v_key g_star ∧ τHT2 s sk m st g_star = d₂ ∧
      transcript s sk tree mark top i (m, g_star) = c ∧
      liveAt s sk tree mark i (m, g_star) = some j ∧
      kindAt s sk tree mark i (m, g_star) = .fresh ∧
      widthAt s sk tree mark i (m, g_star) = w ∧ succ3 g_star) :
    let S₂ := S_key ∪ domTr d₂.2.2.2
    let v₂ : S₂ → BitVec 256 := fun q => g_star q.val
    ∀ g, (Cyl S_key v_key g ∧ τHT2 s sk m st g = d₂ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g) ↔ Cyl S₂ v₂ g := by
  intro S₂ v₂ g
  have hd₂_tr : d₂.2.2.2 = transcriptBefore s sk m (st.tHT2 g_star).val g_star := by
    rw [← hstar.2.1]; rfl
  constructor
  · rintro ⟨hkey, hτ, _⟩ q
    rcases Finset.mem_union.mp q.property with hqk | hqt
    · exact (hkey ⟨q.val, hqk⟩).trans (hstar.1 ⟨q.val, hqk⟩).symm
    · have htr_eq : transcriptBefore s sk m (st.tHT2 g).val g =
          transcriptBefore s sk m (st.tHT2 g_star).val g_star := by
        have := congrArg (fun p => p.2.2.2) (hτ.trans hstar.2.1.symm)
        exact this
      rw [hd₂_tr, mem_domTr_transcriptBefore] at hqt
      have hval := congrFun htr_eq q.val
      unfold transcriptBefore at hval
      simp only [hqt, ↓reduceIte] at hval
      split_ifs at hval with hq2
      · exact Option.some.inj hval
      · cases hval
  · intro hcyl
    have hkey : Cyl S_key v_key g := fun q =>
      (hcyl ⟨q.val, Finset.mem_union_left _ q.property⟩).trans (hstar.1 q)
    have hN : (st.tHT2 g_star).val ≤ CYCLE_LIMIT := Nat.le_of_lt_succ (st.tHT2 g_star).isLt
    have hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m (st.tHT2 g_star).val g_star →
        g q = g_star q := by
      intro q hq
      have hqS : q ∈ S₂ := Finset.mem_union_right _
        (by rw [hd₂_tr, mem_domTr_transcriptBefore]; exact hq)
      exact hcyl ⟨q, hqS⟩
    have hrun_read : ∀ n ≤ (st.tHT2 g_star).val,
        runAt s sk (m, g) n = runAt s sk (m, g_star) n ∧
        readBefore s sk m n g = readBefore s sk m n g_star := fun n hn =>
      runAt_and_readBefore_eq_of_agree s sk m (H.hcov _ g_star hN) hagree hn
    have htScan_le : (st.tScan g_star).val ≤ (st.tHT2 g_star).val := st.mono1 g_star
    have hcut_le : cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tHT2 g_star).val :=
      (show cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tScan g_star).val by
        rw [H.hscan_time g_star hstar.1 hstar.2.2.2.1]
        omega).trans htScan_le
    obtain ⟨hcut, hlive, htr, hfs, hscan, hseed⟩ := cuts_agree_of_runAt s sk tree mark H hstar.1 hkey
      (fun n hn => (hrun_read n hn).1) (fun n hn => (hrun_read n hn).2)
      hagree hstar.2.2.2.1 hcut_le
    have hseen : scanQuery s sk i (m, g_star) ∈ readBefore s sk m (st.tHT2 g_star).val g_star :=
      readBefore_subset_of_le s sk m htScan_le g_star _
        (H.hscan_in_tScan g_star hstar.1 hstar.2.2.2.1)
    have hrep := scan_reply_agrees_of_prefix s sk (H.hcov _ g_star hN) hagree hseen hscan
    have htree : tree (m, g_star) = tree (m, g) :=
      (H.hkey_const g_star hstar.1).1.trans (H.hkey_const g hkey).1.symm
    have hmark : mark (m, g_star) = mark (m, g) :=
      (H.hkey_const g_star hstar.1).2.trans (H.hkey_const g hkey).2.symm
    have htScan_eq : st.tScan g = st.tScan g_star := by
      apply Fin.ext
      rw [H.hscan_time g hkey hlive, H.hscan_time g_star hstar.1 hstar.2.2.2.1, hcut]
    have htHT2_eq : st.tHT2 g = st.tHT2 g_star :=
      lower_endpoints_agree s sk tree mark htScan_eq
        (H.hht2_time g_star hstar.1 hstar.2.2.2.1) (H.hht2_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n hn).1.symm)
    have htr_at : ∀ n ≤ (st.tHT2 g_star).val,
        transcriptBefore s sk m n g = transcriptBefore s sk m n g_star := by
      intro n hn
      funext q
      unfold transcriptBefore
      rw [(hrun_read n hn).2]
      by_cases hq : (q : Query) ∈ readBefore s sk m n g_star
      · rw [if_pos hq, if_pos hq]
        exact congrArg some (hagree q (readBefore_subset_of_le s sk m hn g_star q hq))
      · rw [if_neg hq, if_neg hq]
    have hτ : τHT2 s sk m st g = d₂ := by
      rw [← hstar.2.1]
      unfold τHT2
      rw [htScan_eq, htHT2_eq, htr_at _ htScan_le, htr_at _ le_rfl]
    have hphys : physKind s sk tree mark i (m, g) = physKind s sk tree mark i (m, g_star) := by
      unfold physKind scanReply
      rw [← hmark, hfs, hrep]
    have hkind : kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w := by
      rw [kindAt_fresh_iff, hphys, ← kindAt_fresh_iff]
      exact ⟨hstar.2.2.2.2.1, hstar.2.2.2.2.2.1⟩
    have hsucc3 : succ3 g :=
      (H.hsucc3 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 2)
          (time₁ := st.tHT2 g_star) (time₂ := st.tHT2 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT2_eq]; exact (hrun_read _ le_rfl).1.symm)).mp
          ((H.hsucc3 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2))
    exact ⟨hkey, hτ, htr.trans hstar.2.2.1, hlive, hkind.1, hkind.2, hsucc3⟩

/-- **Theorem 2.2(1) — Stage 1 (`fiber_is_cylinder_1`)**: every nonempty post-HT1 fiber
`F₁ = { g | Cyl S_key v_key g ∧ E₁' g }` is an exact coordinate cylinder `Cyl S₁ v₁`. -/
theorem fiber_is_cylinder_1 {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {c : Tr D} {w : Width} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {d₁ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Tr D × Tr D × Tr D}
    {g_star : D → BitVec 256}
    (hstar : Cyl S_key v_key g_star ∧ τHT1 s sk m st g_star = d₁ ∧
      transcript s sk tree mark top i (m, g_star) = c ∧
      liveAt s sk tree mark i (m, g_star) = some j ∧
      kindAt s sk tree mark i (m, g_star) = .fresh ∧
      widthAt s sk tree mark i (m, g_star) = w ∧ succ3 g_star ∧ succ2 g_star) :
    let S₁ := S_key ∪ domTr d₁.2.2.2.2.2
    let v₁ : S₁ → BitVec 256 := fun q => g_star q.val
    ∀ g, (Cyl S_key v_key g ∧ τHT1 s sk m st g = d₁ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g) ↔ Cyl S₁ v₁ g := by
  intro S₁ v₁ g
  have hd₁_tr : d₁.2.2.2.2.2 = transcriptBefore s sk m (st.tHT1 g_star).val g_star := by
    rw [← hstar.2.1]; rfl
  constructor
  · rintro ⟨hkey, hτ, _⟩ q
    rcases Finset.mem_union.mp q.property with hqk | hqt
    · exact (hkey ⟨q.val, hqk⟩).trans (hstar.1 ⟨q.val, hqk⟩).symm
    · have htr_eq : transcriptBefore s sk m (st.tHT1 g).val g =
          transcriptBefore s sk m (st.tHT1 g_star).val g_star :=
        congrArg (fun p => p.2.2.2.2.2) (hτ.trans hstar.2.1.symm)
      rw [hd₁_tr, mem_domTr_transcriptBefore] at hqt
      have hval := congrFun htr_eq q.val
      unfold transcriptBefore at hval
      simp only [hqt, ↓reduceIte] at hval
      split_ifs at hval with hq2
      · exact Option.some.inj hval
      · cases hval
  · intro hcyl
    have hkey : Cyl S_key v_key g := fun q =>
      (hcyl ⟨q.val, Finset.mem_union_left _ q.property⟩).trans (hstar.1 q)
    have hN : (st.tHT1 g_star).val ≤ CYCLE_LIMIT := Nat.le_of_lt_succ (st.tHT1 g_star).isLt
    have hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m (st.tHT1 g_star).val g_star →
        g q = g_star q := by
      intro q hq
      have hqS : q ∈ S₁ := Finset.mem_union_right _
        (by rw [hd₁_tr, mem_domTr_transcriptBefore]; exact hq)
      exact hcyl ⟨q, hqS⟩
    have hrun_read : ∀ n ≤ (st.tHT1 g_star).val,
        runAt s sk (m, g) n = runAt s sk (m, g_star) n ∧
        readBefore s sk m n g = readBefore s sk m n g_star := fun n hn =>
      runAt_and_readBefore_eq_of_agree s sk m (H.hcov _ g_star hN) hagree hn
    have htHT2_le : (st.tHT2 g_star).val ≤ (st.tHT1 g_star).val := st.mono2 g_star
    have htScan_le : (st.tScan g_star).val ≤ (st.tHT1 g_star).val :=
      (st.mono1 g_star).trans htHT2_le
    have hcut_le : cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tHT1 g_star).val :=
      (show cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tScan g_star).val by
        rw [H.hscan_time g_star hstar.1 hstar.2.2.2.1]
        omega).trans htScan_le
    obtain ⟨hcut, hlive, htr, hfs, hscan, hseed⟩ := cuts_agree_of_runAt s sk tree mark H hstar.1 hkey
      (fun n hn => (hrun_read n hn).1) (fun n hn => (hrun_read n hn).2)
      hagree hstar.2.2.2.1 hcut_le
    have hseen : scanQuery s sk i (m, g_star) ∈ readBefore s sk m (st.tHT1 g_star).val g_star :=
      readBefore_subset_of_le s sk m htScan_le g_star _
        (H.hscan_in_tScan g_star hstar.1 hstar.2.2.2.1)
    have hrep := scan_reply_agrees_of_prefix s sk (H.hcov _ g_star hN) hagree hseen hscan
    have htree : tree (m, g_star) = tree (m, g) :=
      (H.hkey_const g_star hstar.1).1.trans (H.hkey_const g hkey).1.symm
    have hmark : mark (m, g_star) = mark (m, g) :=
      (H.hkey_const g_star hstar.1).2.trans (H.hkey_const g hkey).2.symm
    have htScan_eq : st.tScan g = st.tScan g_star := by
      apply Fin.ext
      rw [H.hscan_time g hkey hlive, H.hscan_time g_star hstar.1 hstar.2.2.2.1, hcut]
    have htHT2_eq : st.tHT2 g = st.tHT2 g_star :=
      lower_endpoints_agree s sk tree mark htScan_eq
        (H.hht2_time g_star hstar.1 hstar.2.2.2.1) (H.hht2_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n (hn.trans htHT2_le)).1.symm)
    have htHT1_eq : st.tHT1 g = st.tHT1 g_star :=
      lower_endpoints_agree s sk tree mark htHT2_eq
        (H.hht1_time g_star hstar.1 hstar.2.2.2.1) (H.hht1_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n hn).1.symm)
    have htr_at : ∀ n ≤ (st.tHT1 g_star).val,
        transcriptBefore s sk m n g = transcriptBefore s sk m n g_star := by
      intro n hn
      funext q
      unfold transcriptBefore
      rw [(hrun_read n hn).2]
      by_cases hq : (q : Query) ∈ readBefore s sk m n g_star
      · rw [if_pos hq, if_pos hq]
        exact congrArg some (hagree q (readBefore_subset_of_le s sk m hn g_star q hq))
      · rw [if_neg hq, if_neg hq]
    have hτ : τHT1 s sk m st g = d₁ := by
      rw [← hstar.2.1]
      unfold τHT1
      rw [htScan_eq, htHT2_eq, htHT1_eq, htr_at _ htScan_le, htr_at _ htHT2_le, htr_at _ le_rfl]
    have hphys : physKind s sk tree mark i (m, g) = physKind s sk tree mark i (m, g_star) := by
      unfold physKind scanReply
      rw [← hmark, hfs, hrep]
    have hkind : kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w := by
      rw [kindAt_fresh_iff, hphys, ← kindAt_fresh_iff]
      exact ⟨hstar.2.2.2.2.1, hstar.2.2.2.2.2.1⟩
    have hsucc3 : succ3 g :=
      (H.hsucc3 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 2)
          (time₁ := st.tHT2 g_star) (time₂ := st.tHT2 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT2_eq]; exact (hrun_read _ htHT2_le).1.symm)).mp
          ((H.hsucc3 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2.1))
    have hsucc2 : succ2 g :=
      (H.hsucc2 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 1)
          (time₁ := st.tHT1 g_star) (time₂ := st.tHT1 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT1_eq]; exact (hrun_read _ le_rfl).1.symm)).mp
          ((H.hsucc2 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2.2))
    exact ⟨hkey, hτ, htr.trans hstar.2.2.1, hlive, hkind.1, hkind.2, hsucc3, hsucc2⟩

/-- **Theorem 2.2(1) — Stage 0 (`fiber_is_cylinder_0`)**: every nonempty post-HT0 fiber
`F₀ = { g | Cyl S_key v_key g ∧ E₀' g }` is an exact coordinate cylinder `Cyl S₀ v₀`. -/
theorem fiber_is_cylinder_0 {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {c : Tr D} {w : Width} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {d₀ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Fin (CYCLE_LIMIT + 1) × Tr D × Tr D × Tr D × Tr D}
    {g_star : D → BitVec 256}
    (hstar : Cyl S_key v_key g_star ∧ τHT0 s sk m st g_star = d₀ ∧
      transcript s sk tree mark top i (m, g_star) = c ∧
      liveAt s sk tree mark i (m, g_star) = some j ∧
      kindAt s sk tree mark i (m, g_star) = .fresh ∧
      widthAt s sk tree mark i (m, g_star) = w ∧
      succ3 g_star ∧ succ2 g_star ∧ succ1 g_star) :
    let S₀ := S_key ∪ domTr d₀.2.2.2.2.2.2.2
    let v₀ : S₀ → BitVec 256 := fun q => g_star q.val
    ∀ g, (Cyl S_key v_key g ∧ τHT0 s sk m st g = d₀ ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧
      succ3 g ∧ succ2 g ∧ succ1 g) ↔ Cyl S₀ v₀ g := by
  intro S₀ v₀ g
  have hd₀_tr : d₀.2.2.2.2.2.2.2 = transcriptBefore s sk m (st.tHT0 g_star).val g_star := by
    rw [← hstar.2.1]; rfl
  constructor
  · rintro ⟨hkey, hτ, _⟩ q
    rcases Finset.mem_union.mp q.property with hqk | hqt
    · exact (hkey ⟨q.val, hqk⟩).trans (hstar.1 ⟨q.val, hqk⟩).symm
    · have htr_eq : transcriptBefore s sk m (st.tHT0 g).val g =
          transcriptBefore s sk m (st.tHT0 g_star).val g_star :=
        congrArg (fun p => p.2.2.2.2.2.2.2) (hτ.trans hstar.2.1.symm)
      rw [hd₀_tr, mem_domTr_transcriptBefore] at hqt
      have hval := congrFun htr_eq q.val
      unfold transcriptBefore at hval
      simp only [hqt, ↓reduceIte] at hval
      split_ifs at hval with hq2
      · exact Option.some.inj hval
      · cases hval
  · intro hcyl
    have hkey : Cyl S_key v_key g := fun q =>
      (hcyl ⟨q.val, Finset.mem_union_left _ q.property⟩).trans (hstar.1 q)
    have hN : (st.tHT0 g_star).val ≤ CYCLE_LIMIT := Nat.le_of_lt_succ (st.tHT0 g_star).isLt
    have hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m (st.tHT0 g_star).val g_star →
        g q = g_star q := by
      intro q hq
      have hqS : q ∈ S₀ := Finset.mem_union_right _
        (by rw [hd₀_tr, mem_domTr_transcriptBefore]; exact hq)
      exact hcyl ⟨q, hqS⟩
    have hrun_read : ∀ n ≤ (st.tHT0 g_star).val,
        runAt s sk (m, g) n = runAt s sk (m, g_star) n ∧
        readBefore s sk m n g = readBefore s sk m n g_star := fun n hn =>
      runAt_and_readBefore_eq_of_agree s sk m (H.hcov _ g_star hN) hagree hn
    have htHT1_le : (st.tHT1 g_star).val ≤ (st.tHT0 g_star).val := st.mono3 g_star
    have htHT2_le : (st.tHT2 g_star).val ≤ (st.tHT0 g_star).val :=
      (st.mono2 g_star).trans htHT1_le
    have htScan_le : (st.tScan g_star).val ≤ (st.tHT0 g_star).val :=
      (st.mono1 g_star).trans htHT2_le
    have hcut_le : cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tHT0 g_star).val :=
      (show cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ (st.tScan g_star).val by
        rw [H.hscan_time g_star hstar.1 hstar.2.2.2.1]
        omega).trans htScan_le
    obtain ⟨hcut, hlive, htr, hfs, hscan, hseed⟩ := cuts_agree_of_runAt s sk tree mark H hstar.1 hkey
      (fun n hn => (hrun_read n hn).1) (fun n hn => (hrun_read n hn).2)
      hagree hstar.2.2.2.1 hcut_le
    have hseen : scanQuery s sk i (m, g_star) ∈ readBefore s sk m (st.tHT0 g_star).val g_star :=
      readBefore_subset_of_le s sk m htScan_le g_star _
        (H.hscan_in_tScan g_star hstar.1 hstar.2.2.2.1)
    have hrep := scan_reply_agrees_of_prefix s sk (H.hcov _ g_star hN) hagree hseen hscan
    have htree : tree (m, g_star) = tree (m, g) :=
      (H.hkey_const g_star hstar.1).1.trans (H.hkey_const g hkey).1.symm
    have hmark : mark (m, g_star) = mark (m, g) :=
      (H.hkey_const g_star hstar.1).2.trans (H.hkey_const g hkey).2.symm
    have htScan_eq : st.tScan g = st.tScan g_star := by
      apply Fin.ext
      rw [H.hscan_time g hkey hlive, H.hscan_time g_star hstar.1 hstar.2.2.2.1, hcut]
    have htHT2_eq : st.tHT2 g = st.tHT2 g_star :=
      lower_endpoints_agree s sk tree mark htScan_eq
        (H.hht2_time g_star hstar.1 hstar.2.2.2.1) (H.hht2_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n (hn.trans htHT2_le)).1.symm)
    have htHT1_eq : st.tHT1 g = st.tHT1 g_star :=
      lower_endpoints_agree s sk tree mark htHT2_eq
        (H.hht1_time g_star hstar.1 hstar.2.2.2.1) (H.hht1_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n (hn.trans htHT1_le)).1.symm)
    have htHT0_eq : st.tHT0 g = st.tHT0 g_star :=
      lower_endpoints_agree s sk tree mark htHT1_eq
        (H.hht0_time g_star hstar.1 hstar.2.2.2.1) (H.hht0_time g hkey hlive)
        htree hmark hseed.symm hrep.symm
        (fun n hn => (hrun_read n hn).1.symm)
    have htr_at : ∀ n ≤ (st.tHT0 g_star).val,
        transcriptBefore s sk m n g = transcriptBefore s sk m n g_star := by
      intro n hn
      funext q
      unfold transcriptBefore
      rw [(hrun_read n hn).2]
      by_cases hq : (q : Query) ∈ readBefore s sk m n g_star
      · rw [if_pos hq, if_pos hq]
        exact congrArg some (hagree q (readBefore_subset_of_le s sk m hn g_star q hq))
      · rw [if_neg hq, if_neg hq]
    have hτ : τHT0 s sk m st g = d₀ := by
      rw [← hstar.2.1]
      unfold τHT0
      rw [htScan_eq, htHT2_eq, htHT1_eq, htHT0_eq,
          htr_at _ htScan_le, htr_at _ htHT2_le, htr_at _ htHT1_le, htr_at _ le_rfl]
    have hphys : physKind s sk tree mark i (m, g) = physKind s sk tree mark i (m, g_star) := by
      unfold physKind scanReply
      rw [← hmark, hfs, hrep]
    have hkind : kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w := by
      rw [kindAt_fresh_iff, hphys, ← kindAt_fresh_iff]
      exact ⟨hstar.2.2.2.2.1, hstar.2.2.2.2.2.1⟩
    have hsucc3 : succ3 g :=
      (H.hsucc3 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 2)
          (time₁ := st.tHT2 g_star) (time₂ := st.tHT2 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT2_eq]; exact (hrun_read _ htHT2_le).1.symm)).mp
          ((H.hsucc3 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2.1))
    have hsucc2 : succ2 g :=
      (H.hsucc2 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 1)
          (time₁ := st.tHT1 g_star) (time₂ := st.tHT1 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT1_eq]; exact (hrun_read _ htHT1_le).1.symm)).mp
          ((H.hsucc2 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2.2.1))
    have hsucc1 : succ1 g :=
      (H.hsucc1 g hkey hlive).mpr
        ((lower_stage_success_congr s sk tree mark (j := j.val) (layer := 0)
          (time₁ := st.tHT0 g_star) (time₂ := st.tHT0 g)
          htree hmark hseed.symm hrep.symm
          (by rw [htHT0_eq]; exact (hrun_read _ le_rfl).1.symm)).mp
          ((H.hsucc1 g_star hstar.1 hstar.2.2.2.1).mp hstar.2.2.2.2.2.2.2.2))
    exact ⟨hkey, hτ, htr.trans hstar.2.2.1, hlive, hkind.1, hkind.2, hsucc3, hsucc2, hsucc1⟩

/-- **Theorem 2.2(2) (`stage3_slice_is_cylinder`)**: each fresh-reply slice `F₃(a)` of the
stage-3 fiber `F₃` is an exact coordinate cylinder `Cyl (S_key ∪ domTr c ∪ {q₀}) v_a`. -/
theorem stage3_slice_is_cylinder {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {S_key : Finset D} {v_key : S_key → BitVec 256}
    {tree₀ : MachineState} {mark₀ : Mark} {c : Tr D} {w : Width} {st : StageTimes D}
    {succ3 succ2 succ1 : (D → BitVec 256) → Prop}
    (H : StageTraceCyl s sk tree mark top m i j S_key v_key tree₀ mark₀ st succ3 succ2 succ1)
    {g_star : D → BitVec 256} {q₀ : D}
    (hstar : Cyl S_key v_key g_star ∧
      transcript s sk tree mark top i (m, g_star) = c ∧
      liveAt s sk tree mark i (m, g_star) = some j ∧
      kindAt s sk tree mark i (m, g_star) = .fresh ∧
      widthAt s sk tree mark i (m, g_star) = w)
    (hq₀ : scanQuery s sk i (m, g_star) = q₀.val)
    (hq₀_fresh : q₀ ∉ S_key ∪ domTr c)
    (a : BitVec 256)
    (ha : Uniform2752.PhysSelect.kind mark₀ (fsAt s sk tree mark i (m, g_star)) a = .fresh w) :
    let S₃ := (S_key ∪ domTr c) ∪ {q₀}
    let v_a : S₃ → BitVec 256 := fun q => if q.val = q₀ then a else g_star q.val
    ∀ g, (Cyl S_key v_key g ∧
      transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧
      g q₀ = a) ↔ Cyl S₃ v_a g := by
  intro S₃ v_a g
  constructor
  · rintro ⟨hkey, htr, _, _, _, hga⟩ q
    by_cases hqq : q.val = q₀
    · simp only [v_a, hqq, ↓reduceIte, hga]
    · simp only [v_a, hqq, ↓reduceIte]
      have hmem : q.val ∈ S_key ∪ domTr c := by
        rcases Finset.mem_union.mp q.property with h1 | h2
        · exact h1
        · exact absurd (Finset.mem_singleton.mp h2) hqq
      rcases Finset.mem_union.mp hmem with hqk | hqt
      · exact (hkey ⟨q.val, hqk⟩).trans (hstar.1 ⟨q.val, hqk⟩).symm
      · rw [← hstar.2.1, mem_domTr_transcript] at hqt
        have hval := congrFun (htr.trans hstar.2.1.symm) q.val
        unfold transcript at hval
        simp only [hqt, ↓reduceIte] at hval
        split_ifs at hval with hq2
        · exact Option.some.inj hval
        · cases hval
  · intro hcyl
    have hkey : Cyl S_key v_key g := fun q => by
      have hne : q.val ≠ q₀ := fun heq => hq₀_fresh (heq ▸ Finset.mem_union_left _ q.property)
      have h1 := hcyl ⟨q.val, Finset.mem_union_left _ (Finset.mem_union_left _ q.property)⟩
      simpa [v_a, hne, hstar.1 q] using h1
    have hN : cutTime s sk (readyOf s sk tree mark) i (m, g_star) ≤ CYCLE_LIMIT :=
      (trace_cut_ready s sk (readyOf s sk tree mark) i (m, g_star) j hstar.2.2.1).1.le
    have hagree : ∀ (q : D),
        (q : Query) ∈ readBefore s sk m (cutTime s sk (readyOf s sk tree mark) i (m, g_star)) g_star →
        g q = g_star q := by
      intro q hq
      have hq_dom : q ∈ domTr c := by
        rw [← hstar.2.1, mem_domTr_transcript]
        exact Or.inl hq
      have hne : q ≠ q₀ := fun heq => hq₀_fresh (heq ▸ Finset.mem_union_right _ hq_dom)
      have h1 := hcyl ⟨q, Finset.mem_union_left _ (Finset.mem_union_right _ hq_dom)⟩
      simpa [v_a, hne] using h1
    have hrun_read : ∀ n ≤ cutTime s sk (readyOf s sk tree mark) i (m, g_star),
        runAt s sk (m, g) n = runAt s sk (m, g_star) n ∧
        readBefore s sk m n g = readBefore s sk m n g_star := fun n hn =>
      runAt_and_readBefore_eq_of_agree s sk m (H.hcov _ g_star hN) hagree hn
    obtain ⟨_, hlive, htr, hfs, hscan, _⟩ := cuts_agree_of_runAt s sk tree mark H hstar.1 hkey
      (fun n hn => (hrun_read n hn).1) (fun n hn => (hrun_read n hn).2)
      hagree hstar.2.2.1 le_rfl
    have hga : g q₀ = a := by
      have h1 := hcyl ⟨q₀, Finset.mem_union_right _ (Finset.mem_singleton_self q₀)⟩
      simpa [v_a] using h1
    have hphys : physKind s sk tree mark i (m, g) = .fresh w := by
      unfold physKind scanReply
      have hmk : mark (m, g) = mark₀ := (H.hkey_const g hkey).2
      have hsq : scanQuery s sk i (m, g) = q₀.val :=
        hscan.trans hq₀
      rw [hmk, hfs, hsq]
      simp only [hashOf, extend, dif_pos q₀.property, hga]
      exact ha
    have hkind := (kindAt_fresh_iff s sk tree mark i (m, g) w).mpr hphys
    exact ⟨hkey, htr.trans hstar.2.1, hlive, hkind.1, hkind.2, hga⟩

/-- **Theorem 2.3 (`post_setup_subcylinders_of_prefix`)**: partitioning a cylinder `Cyl S₀ v₀` by a
stopping time `tEntry` and its revealed prefix `transcriptBefore` yields exact coordinate
sub-cylinders `Cyl (S₀ ∪ domTr tr_setup) v_pre` on which `runState` at `tEntry` is constant
and the block difference decomposes as `≤ setup_s + (runBlocks tEnd - runBlocks tEntry)`. -/
theorem post_setup_subcylinders_of_prefix {m : Message}
    {S₀ : Finset D} {v₀ : S₀ → BitVec 256}
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (tStart tEntry tEnd : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (setup_s : ℕ)
    (htEntry_ge : ∀ g, Cyl S₀ v₀ g → (tStart g).val ≤ (tEntry g).val)
    (htEnd_ge : ∀ g, Cyl S₀ v₀ g → (tEntry g).val ≤ (tEnd g).val)
    (hsetup_le : ∀ g, Cyl S₀ v₀ g →
      runBlocks s sk (m, g) (tEntry g).val - runBlocks s sk (m, g) (tStart g).val ≤ setup_s)
    (hstop_entry : ∀ g₁ g₂, Cyl S₀ v₀ g₁ → Cyl S₀ v₀ g₂ →
      (∀ k ≤ (tEntry g₁).val, runAt s sk (m, g₁) k = runAt s sk (m, g₂) k) →
      tEntry g₂ = tEntry g₁)
    {n_entry : Fin (CYCLE_LIMIT + 1)} {tr_setup : Tr D} {g₁ : D → BitVec 256}
    (hg₁ : Cyl S₀ v₀ g₁ ∧ tEntry g₁ = n_entry ∧
      transcriptBefore s sk m (tEntry g₁).val g₁ = tr_setup) :
    let S_pre := S₀ ∪ domTr tr_setup
    let v_pre : S_pre → BitVec 256 := fun q => g₁ q.val
    (∀ g, (Cyl S₀ v₀ g ∧ tEntry g = n_entry ∧
        transcriptBefore s sk m (tEntry g).val g = tr_setup) ↔ Cyl S_pre v_pre g) ∧
    (∀ g, Cyl S_pre v_pre g →
      runState s sk (m, g) (tEntry g).val = runState s sk (m, g₁) (tEntry g₁).val ∧
      runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tStart g).val ≤
        setup_s + (runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tEntry g).val)) := by
  intro S_pre v_pre
  have htr₁ : tr_setup = transcriptBefore s sk m (tEntry g₁).val g₁ := hg₁.2.2.symm
  have hiff : ∀ g, (Cyl S₀ v₀ g ∧ tEntry g = n_entry ∧
      transcriptBefore s sk m (tEntry g).val g = tr_setup) ↔ Cyl S_pre v_pre g := by
    intro g
    constructor
    · rintro ⟨hc0, hte, htr⟩ q
      rcases Finset.mem_union.mp q.property with hq0 | hqt
      · exact (hc0 ⟨q.val, hq0⟩).trans (hg₁.1 ⟨q.val, hq0⟩).symm
      · rw [htr₁, mem_domTr_transcriptBefore] at hqt
        have hval := congrFun (htr.trans hg₁.2.2.symm) q.val
        unfold transcriptBefore at hval
        simp only [hqt, ↓reduceIte] at hval
        split_ifs at hval with hq2
        · exact Option.some.inj hval
        · cases hval
    · intro hcyl
      have hc0 : Cyl S₀ v₀ g := fun q =>
        (hcyl ⟨q.val, Finset.mem_union_left _ q.property⟩).trans (hg₁.1 q)
      have hN : (tEntry g₁).val ≤ CYCLE_LIMIT := Nat.le_of_lt_succ (tEntry g₁).isLt
      have hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m (tEntry g₁).val g₁ → g q = g₁ q := by
        intro q hq
        exact hcyl ⟨q, Finset.mem_union_right _
          (by rw [htr₁, mem_domTr_transcriptBefore]; exact hq)⟩
      have hrr := runAt_and_readBefore_eq_of_agree s sk m (hcov _ g₁ hN) hagree le_rfl
      have stopPrefix (k : ℕ) (hk : k ≤ (tEntry g₁).val) :
          runAt s sk (m, g₁) k = runAt s sk (m, g) k :=
        (runAt_and_readBefore_eq_of_agree s sk m (hcov _ g₁ hN) hagree hk).1.symm
      have hte : tEntry g = tEntry g₁ := hstop_entry g₁ g hg₁.1 hc0 stopPrefix
      have htr : transcriptBefore s sk m (tEntry g).val g = tr_setup := by
        rw [hte, ← hg₁.2.2]
        funext q
        unfold transcriptBefore
        rw [hrr.2]
        by_cases hq : (q : Query) ∈ readBefore s sk m (tEntry g₁).val g₁
        · rw [if_pos hq, if_pos hq]; exact congrArg some (hagree q hq)
        · rw [if_neg hq, if_neg hq]
      exact ⟨hc0, hte.trans hg₁.2.1, htr⟩
  refine ⟨hiff, fun g hcyl => ?_⟩
  obtain ⟨hc0, hte, _⟩ := (hiff g).mpr hcyl
  have hN : (tEntry g₁).val ≤ CYCLE_LIMIT := Nat.le_of_lt_succ (tEntry g₁).isLt
  have hagree : ∀ (q : D), (q : Query) ∈ readBefore s sk m (tEntry g₁).val g₁ → g q = g₁ q := by
    intro q hq
    exact hcyl ⟨q, Finset.mem_union_right _
      (by rw [htr₁, mem_domTr_transcriptBefore]; exact hq)⟩
  have hrr := runAt_and_readBefore_eq_of_agree s sk m (hcov _ g₁ hN) hagree le_rfl
  have hte_eq : tEntry g = tEntry g₁ := hte.trans hg₁.2.1.symm
  constructor
  · unfold runState
    rw [hte_eq, hrr.1]
  · have hm1 := runBlocks_mono s sk (m, g) (htEntry_ge g hc0)
    have hm2 := runBlocks_mono s sk (m, g) (htEnd_ge g hc0)
    have hsb := hsetup_le g hc0
    omega

/-- The endpoint-based stopping premise implies the prefix-based one. -/
theorem post_setup_subcylinders {m : Message}
    {S₀ : Finset D} {v₀ : S₀ → BitVec 256}
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (tStart tEntry tEnd : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (setup_s : ℕ)
    (htEntry_ge : ∀ g, Cyl S₀ v₀ g → (tStart g).val ≤ (tEntry g).val)
    (htEnd_ge : ∀ g, Cyl S₀ v₀ g → (tEntry g).val ≤ (tEnd g).val)
    (hsetup_le : ∀ g, Cyl S₀ v₀ g →
      runBlocks s sk (m, g) (tEntry g).val - runBlocks s sk (m, g) (tStart g).val ≤ setup_s)
    (hstop_entry : ∀ g₁ g₂, Cyl S₀ v₀ g₁ → Cyl S₀ v₀ g₂ →
      runAt s sk (m, g₁) (tEntry g₁).val = runAt s sk (m, g₂) (tEntry g₁).val →
      tEntry g₂ = tEntry g₁)
    {n_entry : Fin (CYCLE_LIMIT + 1)} {tr_setup : Tr D} {g₁ : D → BitVec 256}
    (hg₁ : Cyl S₀ v₀ g₁ ∧ tEntry g₁ = n_entry ∧
      transcriptBefore s sk m (tEntry g₁).val g₁ = tr_setup) :
    let S_pre := S₀ ∪ domTr tr_setup
    let v_pre : S_pre → BitVec 256 := fun q => g₁ q.val
    (∀ g, (Cyl S₀ v₀ g ∧ tEntry g = n_entry ∧
        transcriptBefore s sk m (tEntry g).val g = tr_setup) ↔ Cyl S_pre v_pre g) ∧
    (∀ g, Cyl S_pre v_pre g →
      runState s sk (m, g) (tEntry g).val = runState s sk (m, g₁) (tEntry g₁).val ∧
      runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tStart g).val ≤
        setup_s + (runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tEntry g).val)) :=
  post_setup_subcylinders_of_prefix s sk hcov tStart tEntry tEnd setup_s htEntry_ge htEnd_ge hsetup_le
    (fun g₁ g₂ h₁ h₂ hprefix => hstop_entry g₁ g₂ h₁ h₂ (hprefix _ le_rfl)) hg₁

/-- The realized entry observations give a disjoint finite partition of the base cylinder. -/
theorem post_setup_partition_of_prefix {m : Message}
    {S₀ : Finset D} {v₀ : S₀ → BitVec 256}
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (tStart tEntry tEnd : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (setup_s : ℕ)
    (htEntry_ge : ∀ g, Cyl S₀ v₀ g → (tStart g).val ≤ (tEntry g).val)
    (htEnd_ge : ∀ g, Cyl S₀ v₀ g → (tEntry g).val ≤ (tEnd g).val)
    (hsetup_le : ∀ g, Cyl S₀ v₀ g →
      runBlocks s sk (m, g) (tEntry g).val - runBlocks s sk (m, g) (tStart g).val ≤ setup_s)
    (hstop_entry : ∀ g₁ g₂, Cyl S₀ v₀ g₁ → Cyl S₀ v₀ g₂ →
      (∀ k ≤ (tEntry g₁).val, runAt s sk (m, g₁) k = runAt s sk (m, g₂) k) →
      tEntry g₂ = tEntry g₁) :
    let observe (g : D → BitVec 256) :=
      (tEntry g, transcriptBefore s sk m (tEntry g).val g)
    let Entry := {a : Fin (CYCLE_LIMIT + 1) × Tr D // ∃ g, Cyl S₀ v₀ g ∧ observe g = a}
    ∃ (sites : Entry → Finset D) (values : ∀ a, sites a → BitVec 256)
      (entryState : Entry → MachineState),
      (∀ a g, Cyl (sites a) (values a) g ↔ Cyl S₀ v₀ g ∧ observe g = a.val) ∧
      (∀ g, Cyl S₀ v₀ g ↔ ∃ a, Cyl (sites a) (values a) g) ∧
      (∀ a b g, Cyl (sites a) (values a) g → Cyl (sites b) (values b) g → a = b) ∧
      (∀ a g, Cyl (sites a) (values a) g →
        runState s sk (m, g) (tEntry g).val = entryState a ∧
        runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tStart g).val ≤
          setup_s + (runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) (tEntry g).val)) := by
  intro observe Entry
  let rep (a : Entry) : D → BitVec 256 := Classical.choose a.property
  have repObs (a : Entry) : Cyl S₀ v₀ (rep a) ∧ observe (rep a) = a.val :=
    Classical.choose_spec a.property
  let sites (a : Entry) := S₀ ∪ domTr a.val.2
  let values (a : Entry) (q : sites a) := rep a q.val
  let entryState (a : Entry) := runState s sk (m, rep a) (tEntry (rep a)).val
  have slice (a : Entry) :=
    post_setup_subcylinders_of_prefix s sk hcov tStart tEntry tEnd setup_s
      htEntry_ge htEnd_ge hsetup_le hstop_entry
      (g₁ := rep a) (n_entry := a.val.1) (tr_setup := a.val.2)
      ⟨(repObs a).1, congrArg Prod.fst (repObs a).2, congrArg Prod.snd (repObs a).2⟩
  have identifies (a : Entry) (g : D → BitVec 256) :
      Cyl (sites a) (values a) g ↔ Cyl S₀ v₀ g ∧ observe g = a.val := by
    constructor
    · intro same
      obtain ⟨base, time, trace⟩ := ((slice a).1 g).mpr same
      exact ⟨base, Prod.ext time trace⟩
    · rintro ⟨base, eq⟩
      exact ((slice a).1 g).mp ⟨base, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  refine ⟨sites, values, entryState, identifies, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro base
      let a : Entry := ⟨observe g, ⟨g, base, rfl⟩⟩
      exact ⟨a, (identifies a g).mpr ⟨base, rfl⟩⟩
    · rintro ⟨a, same⟩
      exact ((identifies a g).mp same).1
  · intro a b g ha hb
    exact Subtype.ext (((identifies a g).mp ha).2.symm.trans ((identifies b g).mp hb).2)
  · intro a g same
    exact (slice a).2 g same

/-! ## 3. Site-indexed adaptive exchange bijection `ordinalCoupleEquiv` -/

/-- State of the `T`-step adaptive exchange loop. -/
structure CoupleState (Q I : Type) where
  z : Q → BitVec 256
  ω : I → BitVec 256
  hist : List (BitVec 256)
  usedQ : List Q
  usedI : List I
  stopped : Bool

/-- One forward step of `ordinalCouple`: reads `z q`, swaps `(z q, ω idx)`, and records `z q`. -/
def coupleStep {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (t : ℕ)
    (st : CoupleState Q I) : CoupleState Q I :=
  if st.stopped then st
  else match stepReq t st.hist with
  | none => { st with stopped := true }
  | some (q, idx) =>
    if q ∈ st.usedQ ∨ idx ∈ st.usedI then { st with stopped := true }
    else
      { z := Function.update st.z q (st.ω idx)
        ω := Function.update st.ω idx (st.z q)
        hist := st.hist ++ [st.z q]
        usedQ := q :: st.usedQ
        usedI := idx :: st.usedI
        stopped := false }

/-- One inverse step of `ordinalUncouple`: reads `ω idx`, swaps `(z q, ω idx)`, and records `ω idx`. -/
def uncoupleStep {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (t : ℕ)
    (st : CoupleState Q I) : CoupleState Q I :=
  if st.stopped then st
  else match stepReq t st.hist with
  | none => { st with stopped := true }
  | some (q, idx) =>
    if q ∈ st.usedQ ∨ idx ∈ st.usedI then { st with stopped := true }
    else
      { z := Function.update st.z q (st.ω idx)
        ω := Function.update st.ω idx (st.z q)
        hist := st.hist ++ [st.ω idx]
        usedQ := q :: st.usedQ
        usedI := idx :: st.usedI
        stopped := false }

def coupleRun {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) :
    ℕ → (Q → BitVec 256) × (I → BitVec 256) → CoupleState Q I
  | 0, (z, ω) => ⟨z, ω, [], [], [], false⟩
  | t + 1, p => coupleStep stepReq t (coupleRun stepReq t p)

def uncoupleRun {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) :
    ℕ → (Q → BitVec 256) × (I → BitVec 256) → CoupleState Q I
  | 0, (z, ω) => ⟨z, ω, [], [], [], false⟩
  | t + 1, p => uncoupleStep stepReq t (uncoupleRun stepReq t p)

/-- Forward adaptive coupling map `(z₀, ω₀) ↦ (z_T, ω_T)`. -/
def ordinalCouple {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ)
    (p : (Q → BitVec 256) × (I → BitVec 256)) :
    (Q → BitVec 256) × (I → BitVec 256) :=
  let st := coupleRun stepReq T p
  (st.z, st.ω)

/-- Inverse adaptive coupling map `(z_T, ω_T) ↦ (z₀, ω₀)`. -/
def ordinalUncouple {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ)
    (p : (Q → BitVec 256) × (I → BitVec 256)) :
    (Q → BitVec 256) × (I → BitVec 256) :=
  let st := uncoupleRun stepReq T p
  (st.z, st.ω)

private theorem coupleStep_preserves {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (t : ℕ) (st : CoupleState Q I) :
    (∀ q ∈ st.usedQ, q ∈ (coupleStep stepReq t st).usedQ ∧
      (coupleStep stepReq t st).z q = st.z q) ∧
    (∀ idx ∈ st.usedI, idx ∈ (coupleStep stepReq t st).usedI ∧
      (coupleStep stepReq t st).ω idx = st.ω idx) := by
  unfold coupleStep
  split_ifs with hstop
  · exact ⟨fun q hq => ⟨hq, rfl⟩, fun idx hidx => ⟨hidx, rfl⟩⟩
  · cases hreq : stepReq t st.hist with
    | none => exact ⟨fun q hq => ⟨hq, rfl⟩, fun idx hidx => ⟨hidx, rfl⟩⟩
    | some p =>
      rcases p with ⟨q', idx'⟩
      split_ifs with hrep
      · exact ⟨fun q hq => ⟨hq, rfl⟩, fun idx hidx => ⟨hidx, rfl⟩⟩
      · push_neg at hrep
        refine ⟨fun q hq => ⟨List.mem_cons_of_mem _ hq, ?_⟩,
                fun idx hidx => ⟨List.mem_cons_of_mem _ hidx, ?_⟩⟩
        · exact Function.update_of_ne (fun h => hrep.1 (h ▸ hq)) _ _
        · exact Function.update_of_ne (fun h => hrep.2 (h ▸ hidx)) _ _

private theorem coupleRun_unused {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I))
    (z₀ : Q → BitVec 256) (ω₀ : I → BitVec 256) :
    ∀ t,
      (∀ q ∉ (coupleRun stepReq t (z₀, ω₀)).usedQ, (coupleRun stepReq t (z₀, ω₀)).z q = z₀ q) ∧
      (∀ idx ∉ (coupleRun stepReq t (z₀, ω₀)).usedI, (coupleRun stepReq t (z₀, ω₀)).ω idx = ω₀ idx)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | t + 1 => by
    obtain ⟨ihQ, ihI⟩ := coupleRun_unused stepReq z₀ ω₀ t
    simp only [coupleRun]
    generalize coupleRun stepReq t (z₀, ω₀) = st at ihQ ihI ⊢
    unfold coupleStep
    split_ifs with hstop
    · exact ⟨ihQ, ihI⟩
    · cases stepReq t st.hist with
      | none => exact ⟨ihQ, ihI⟩
      | some p =>
        rcases p with ⟨q', idx'⟩
        split_ifs with hrep
        · exact ⟨ihQ, ihI⟩
        · refine ⟨fun q hq => ?_, fun idx hidx => ?_⟩
          · have hq1 : q ≠ q' := fun h => hq (h ▸ List.mem_cons_self ..)
            have hq2 : q ∉ st.usedQ := fun h => hq (List.mem_cons_of_mem _ h)
            rw [Function.update_of_ne hq1, ihQ q hq2]
          · have hi1 : idx ≠ idx' := fun h => hidx (h ▸ List.mem_cons_self ..)
            have hi2 : idx ∉ st.usedI := fun h => hidx (List.mem_cons_of_mem _ h)
            rw [Function.update_of_ne hi1, ihI idx hi2]

private theorem coupleRun_used_stable {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I))
    (p : (Q → BitVec 256) × (I → BitVec 256)) :
    ∀ {t T}, t ≤ T →
      (∀ q ∈ (coupleRun stepReq t p).usedQ, q ∈ (coupleRun stepReq T p).usedQ ∧
        (coupleRun stepReq T p).z q = (coupleRun stepReq t p).z q) ∧
      (∀ idx ∈ (coupleRun stepReq t p).usedI, idx ∈ (coupleRun stepReq T p).usedI ∧
        (coupleRun stepReq T p).ω idx = (coupleRun stepReq t p).ω idx) := by
  intro t T hle
  induction hle with
  | refl => exact ⟨fun q hq => ⟨hq, rfl⟩, fun idx hidx => ⟨hidx, rfl⟩⟩
  | @step T' _ ih =>
    obtain ⟨ihQ, ihI⟩ := ih
    obtain ⟨hsQ, hsI⟩ := coupleStep_preserves stepReq T' (coupleRun stepReq T' p)
    refine ⟨fun q hq => ?_, fun idx hidx => ?_⟩
    · obtain ⟨hq', hzq'⟩ := ihQ q hq
      obtain ⟨hq'', hzq''⟩ := hsQ q hq'
      exact ⟨hq'', hzq''.trans hzq'⟩
    · obtain ⟨hi', hωi'⟩ := ihI idx hidx
      obtain ⟨hi'', hωi''⟩ := hsI idx hi'
      exact ⟨hi'', hωi''.trans hωi'⟩

/-- **Theorem 2.4(2)**: at every active step `t < T` issuing `(q, idx)`, the coupled output
satisfies `(ordinalCouple stepReq T (z₀, ω₀)).2 idx = z₀ q` and `.1 q = ω₀ idx`. -/
theorem ordinalCouple_active_eq {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) {T t : ℕ} (ht : t < T)
    (z₀ : Q → BitVec 256) (ω₀ : I → BitVec 256) {q : Q} {idx : I}
    (hnotstop : (coupleRun stepReq t (z₀, ω₀)).stopped = false)
    (hreq : stepReq t (coupleRun stepReq t (z₀, ω₀)).hist = some (q, idx))
    (hq : q ∉ (coupleRun stepReq t (z₀, ω₀)).usedQ)
    (hidx : idx ∉ (coupleRun stepReq t (z₀, ω₀)).usedI) :
    (ordinalCouple stepReq T (z₀, ω₀)).2 idx = z₀ q ∧
    (ordinalCouple stepReq T (z₀, ω₀)).1 q = ω₀ idx := by
  have hun := coupleRun_unused stepReq z₀ ω₀ t
  have hstep : coupleRun stepReq (t + 1) (z₀, ω₀) =
      { z := Function.update (coupleRun stepReq t (z₀, ω₀)).z q
               ((coupleRun stepReq t (z₀, ω₀)).ω idx)
        ω := Function.update (coupleRun stepReq t (z₀, ω₀)).ω idx
               ((coupleRun stepReq t (z₀, ω₀)).z q)
        hist := (coupleRun stepReq t (z₀, ω₀)).hist ++ [(coupleRun stepReq t (z₀, ω₀)).z q]
        usedQ := q :: (coupleRun stepReq t (z₀, ω₀)).usedQ
        usedI := idx :: (coupleRun stepReq t (z₀, ω₀)).usedI
        stopped := false } := by
    simp [coupleRun, coupleStep, hnotstop, hreq, hq, hidx]
  have hstab := coupleRun_used_stable stepReq (z₀, ω₀) (Nat.succ_le_of_lt ht)
  have hq_mem : q ∈ (coupleRun stepReq (t + 1) (z₀, ω₀)).usedQ := by rw [hstep]; simp
  have hi_mem : idx ∈ (coupleRun stepReq (t + 1) (z₀, ω₀)).usedI := by rw [hstep]; simp
  have hω_eq := (hstab.2 idx hi_mem).2
  have hz_eq := (hstab.1 q hq_mem).2
  rw [hstep] at hω_eq hz_eq
  simp only [Function.update_self] at hω_eq hz_eq
  exact ⟨hω_eq.trans (hun.1 q hq), hz_eq.trans (hun.2 idx hidx)⟩

/-- Reconstruct the cursor by replaying the answers already observed. -/
def replayedRequest {State Q I : Type} (initial : State)
    (next : State → Option (Q × I)) (advance : State → BitVec 256 → State)
    (_ : ℕ) (answers : List (BitVec 256)) : Option (Q × I) :=
  next (answers.foldl advance initial)

/-- Each active request in the physical prefix keeps its answer at its final ordinal rank. -/
theorem ordinalCouple_of_replayed_prefix {State Q I : Type} [DecidableEq Q] [DecidableEq I]
    (initial : State) (next : State → Option (Q × I))
    (advance : State → BitVec 256 → State)
    (z₀ : Q → BitVec 256) (ω₀ : I → BitVec 256)
    (state : ℕ → State) (site : ℕ → Q × I) (len horizon : ℕ) (covered : len ≤ horizon)
    (start : state 0 = initial)
    (scheduled : ∀ t < len, next (state t) = some (site t))
    (transition : ∀ t < len, state (t + 1) = advance (state t) (z₀ (site t).1))
    (queryDistinct : ∀ i j, i < j → j < len → (site i).1 ≠ (site j).1)
    (rankDistinct : ∀ i j, i < j → j < len → (site i).2 ≠ (site j).2) :
    ∀ t < len, (ordinalCouple (replayedRequest initial next advance) horizon (z₀, ω₀)).2
      (site t).2 = z₀ (site t).1 := by
  let request := replayedRequest initial next advance
  let before (t : ℕ) := coupleRun request t (z₀, ω₀)
  let Matches (t : ℕ) :=
    (before t).hist.foldl advance initial = state t ∧ (before t).stopped = false ∧
      (∀ q ∈ (before t).usedQ, ∃ k < t, (site k).1 = q) ∧
      (∀ i ∈ (before t).usedI, ∃ k < t, (site k).2 = i)
  have fresh (t : ℕ) (ht : t < len) (matchState : Matches t) :
      request t (before t).hist = some (site t) ∧
        (site t).1 ∉ (before t).usedQ ∧ (site t).2 ∉ (before t).usedI := by
    refine ⟨?_, ?_, ?_⟩
    · change next ((before t).hist.foldl advance initial) = some (site t)
      rw [matchState.1]
      exact scheduled t ht
    · intro used
      obtain ⟨k, hk, eq⟩ := matchState.2.2.1 _ used
      exact queryDistinct k t hk ht eq
    · intro used
      obtain ⟨k, hk, eq⟩ := matchState.2.2.2 _ used
      exact rankDistinct k t hk ht eq
  have replay : ∀ t ≤ len, Matches t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨start.symm, rfl, ?_, ?_⟩
      · intro q used
        cases used
      · intro i used
        cases used
    | succ t ih =>
      intro ht
      have lt : t < len := Nat.lt_of_succ_le ht
      have prior := ih (Nat.le_of_lt lt)
      obtain ⟨req, unusedQ, unusedI⟩ := fresh t lt prior
      have reqPair : request t (before t).hist = some ((site t).1, (site t).2) := req
      have zEq : (before t).z (site t).1 = z₀ (site t).1 :=
        (coupleRun_unused request z₀ ω₀ t).1 _ unusedQ
      have step : before (t + 1) =
          { z := Function.update (before t).z (site t).1 ((before t).ω (site t).2)
            ω := Function.update (before t).ω (site t).2 (z₀ (site t).1)
            hist := (before t).hist ++ [z₀ (site t).1]
            usedQ := (site t).1 :: (before t).usedQ
            usedI := (site t).2 :: (before t).usedI
            stopped := false } := by
        change coupleStep request t (before t) = _
        simp [coupleStep, prior.2.1, reqPair, unusedQ, unusedI, zEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (before (t + 1)).hist.foldl advance initial = state (t + 1)
        rw [step]
        simp only [List.foldl_append]
        change advance ((before t).hist.foldl advance initial) (z₀ (site t).1) = state (t + 1)
        rw [prior.1]
        exact (transition t lt).symm
      · change (before (t + 1)).stopped = false
        rw [step]
      · intro q used
        change q ∈ (before (t + 1)).usedQ at used
        rw [step, List.mem_cons] at used
        rcases used with equal | earlier
        · subst q
          exact ⟨t, Nat.lt_succ_self t, rfl⟩
        · obtain ⟨k, hk, eq⟩ := prior.2.2.1 q earlier
          exact ⟨k, hk.trans (Nat.lt_succ_self t), eq⟩
      · intro i used
        change i ∈ (before (t + 1)).usedI at used
        rw [step, List.mem_cons] at used
        rcases used with equal | earlier
        · subst i
          exact ⟨t, Nat.lt_succ_self t, rfl⟩
        · obtain ⟨k, hk, eq⟩ := prior.2.2.2 i earlier
          exact ⟨k, hk.trans (Nat.lt_succ_self t), eq⟩
  intro t ht
  have info := replay t (Nat.le_of_lt ht)
  obtain ⟨req, unusedQ, unusedI⟩ := fresh t ht info
  exact (ordinalCouple_active_eq request (ht.trans_le covered) z₀ ω₀
    info.2.1 req unusedQ unusedI).1

private theorem uncoupleRun_replay {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ)
    (z₀ : Q → BitVec 256) (ω₀ : I → BitVec 256) :
    ∀ t ≤ T,
      let c := coupleRun stepReq t (z₀, ω₀)
      let u := uncoupleRun stepReq t (ordinalCouple stepReq T (z₀, ω₀))
      u.hist = c.hist ∧ u.usedQ = c.usedQ ∧ u.usedI = c.usedI ∧ u.stopped = c.stopped ∧
      (∀ q, u.z q = if q ∈ c.usedQ then z₀ q else (ordinalCouple stepReq T (z₀, ω₀)).1 q) ∧
      (∀ idx, u.ω idx = if idx ∈ c.usedI then ω₀ idx else (ordinalCouple stepReq T (z₀, ω₀)).2 idx) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [coupleRun, uncoupleRun, ordinalCouple]
  | succ t ih =>
    intro ht
    obtain ⟨hhist, huQ, huI, hstop, hz, hω⟩ := ih (Nat.le_of_succ_le ht)
    simp only [coupleRun, uncoupleRun]
    generalize hc : coupleRun stepReq t (z₀, ω₀) = c at hhist huQ huI hstop hz hω
    generalize hu : uncoupleRun stepReq t (ordinalCouple stepReq T (z₀, ω₀)) = u at
      hhist huQ huI hstop hz hω
    unfold coupleStep uncoupleStep
    rw [hstop, hhist, huQ, huI]
    by_cases hs : c.stopped = true
    · simp only [hs, ↓reduceIte]
      exact ⟨hhist, huQ, huI, hstop, hz, hω⟩
    · have hs' : c.stopped = false := Bool.eq_false_iff.mpr hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte]
      cases hreq : stepReq t c.hist with
      | none =>
        simp only [hhist, huQ, huI]
        exact ⟨rfl, rfl, rfl, rfl, hz, hω⟩
      | some p =>
        rcases p with ⟨q, idx⟩
        by_cases hrep : q ∈ c.usedQ ∨ idx ∈ c.usedI
        · simp only [hrep, ↓reduceIte]
          exact ⟨hhist, huQ, huI, rfl, hz, hω⟩
        · simp only [hrep, ↓reduceIte]
          push_neg at hrep
          have hact := ordinalCouple_active_eq stepReq ht z₀ ω₀
            (hc ▸ hs') (hc ▸ hreq) (hc ▸ hrep.1) (hc ▸ hrep.2)
          have hun := coupleRun_unused stepReq z₀ ω₀ t
          rw [hc] at hun
          have hu_ω : u.ω idx = z₀ q := by
            rw [hω idx, if_neg hrep.2, hact.1]
          have hu_z : u.z q = ω₀ idx := by
            rw [hz q, if_neg hrep.1, hact.2]
          have hc_z : c.z q = z₀ q := hun.1 q hrep.1
          refine ⟨by rw [hhist, hu_ω, hc_z], by rw [huQ], by rw [huI], rfl, ?_, ?_⟩
          · intro q'
            by_cases hqq : q' = q
            · subst hqq
              simp [Function.update_self, hu_ω]
            · rw [Function.update_of_ne hqq, hz q']
              simp [hqq]
          · intro idx'
            by_cases hii : idx' = idx
            · subst hii
              simp [Function.update_self, hu_z]
            · rw [Function.update_of_ne hii, hω idx']
              simp [hii]

theorem ordinalUncouple_ordinalCouple {Q I : Type} [DecidableEq Q] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ)
    (p : (Q → BitVec 256) × (I → BitVec 256)) :
    ordinalUncouple stepReq T (ordinalCouple stepReq T p) = p := by
  rcases p with ⟨z₀, ω₀⟩
  obtain ⟨_, _, _, _, hz, hω⟩ := uncoupleRun_replay stepReq T z₀ ω₀ T le_rfl
  have hun := coupleRun_unused stepReq z₀ ω₀ T
  ext q
  · change (uncoupleRun stepReq T (ordinalCouple stepReq T (z₀, ω₀))).z q = z₀ q
    rw [hz q]
    by_cases hq : q ∈ (coupleRun stepReq T (z₀, ω₀)).usedQ
    · rw [if_pos hq]
    · rw [if_neg hq]; exact hun.1 q hq
  · change (uncoupleRun stepReq T (ordinalCouple stepReq T (z₀, ω₀))).ω q = ω₀ q
    rw [hω q]
    by_cases hi : q ∈ (coupleRun stepReq T (z₀, ω₀)).usedI
    · rw [if_pos hi]
    · rw [if_neg hi]; exact hun.2 q hi

/-- **Theorem 2.4(1) (`ordinalCoupleEquiv`)**: the `T`-step adaptive exchange map is a
bijection (`Equiv.Perm`) on `(Q → BitVec 256) × (I → BitVec 256)`. -/
def ordinalCoupleEquiv {Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ) :
    Equiv.Perm ((Q → BitVec 256) × (I → BitVec 256)) :=
  Equiv.ofBijective (ordinalCouple stepReq T)
    ((Finite.injective_iff_bijective).mp
      (Function.LeftInverse.injective (ordinalUncouple_ordinalCouple stepReq T)))

/-- **Theorem 2.4(3) (`expect_ordinal_coupled_le`)**: transfers any expectation over free
oracle answers `z : Q → BitVec 256` to an expectation over independent uniform site-ordinal
arrays `ω : I → BitVec 256` whenever `Φ z₀ ≤ Ψ (ordinalCouple stepReq T (z₀, ω₀)).2`. -/
theorem expect_ordinal_coupled_le {Q I : Type}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    (stepReq : ℕ → List (BitVec 256) → Option (Q × I)) (T : ℕ)
    (Φ : (Q → BitVec 256) → ℝ) (Ψ : (I → BitVec 256) → ℝ)
    (hdom : ∀ z₀ ω₀, Φ z₀ ≤ Ψ (ordinalCouple stepReq T (z₀, ω₀)).2) :
    (𝔼 z : Q → BitVec 256, Φ z) ≤ 𝔼 ω : I → BitVec 256, Ψ ω := by
  have h1 : (𝔼 z : Q → BitVec 256, Φ z) =
      𝔼 p : (Q → BitVec 256) × (I → BitVec 256), Φ p.1 := (ex_fst Φ).symm
  have h2 : (𝔼 p : (Q → BitVec 256) × (I → BitVec 256), Φ p.1) ≤
      𝔼 p : (Q → BitVec 256) × (I → BitVec 256),
        Ψ ((ordinalCoupleEquiv stepReq T p).2) :=
    Finset.expect_le_expect fun p _ => hdom p.1 p.2
  have h3 : (𝔼 p : (Q → BitVec 256) × (I → BitVec 256),
        Ψ ((ordinalCoupleEquiv stepReq T p).2)) =
      𝔼 p : (Q → BitVec 256) × (I → BitVec 256), Ψ p.2 :=
    ex_equiv (ordinalCoupleEquiv stepReq T) (fun p => Ψ p.2)
  exact (h1.trans_le h2).trans_eq (h3.trans (ex_snd Ψ))

#print axioms expect_cyl_factor
#print axioms expect_of_disjoint_cyl_partition
#print axioms keyView_eq_of_cyl
#print axioms calls_execute_subset
#print axioms fiber_is_cylinder_0
#print axioms fiber_is_cylinder_1
#print axioms fiber_is_cylinder_2
#print axioms stage3_slice_is_cylinder
#print axioms post_setup_subcylinders_of_prefix
#print axioms post_setup_subcylinders
#print axioms post_setup_partition_of_prefix
#print axioms ordinalCouple_active_eq
#print axioms ordinalCouple_of_replayed_prefix
#print axioms ordinalUncouple_ordinalCouple
#print axioms ordinalCoupleEquiv
#print axioms expect_ordinal_coupled_le

end
end Alias29.U2752.LogCap.Price
