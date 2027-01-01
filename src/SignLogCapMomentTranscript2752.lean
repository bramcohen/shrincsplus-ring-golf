import SignLogCapMomentSetup2752
import HonestSaltWire
import Uniform2752PhysSelect

/-! # Transcript conditioning, unread scan coordinate, and fiber selection laws
(`7.8.5.6`, `7.8.5.6.5`, `7.8.5.6.5.1`)

Formalizes `docs/reduction/SignerPhysicalCalls2752.md` and `docs/reduction/SignerReplayPrice2752.md` §1:
* **§1 (`7.8.5.6.5.1`)**: `BeforeScan` / `BeforeScanList` invariant on issued query lists before
  scan `n`, closed under `[]`, `++`, monotonicity, single scan-step emission, and counter induction,
  and `scan_not_before` proving via `SaltWire.stream_injective` and `SaltWire.seed_ne` that for
  `n < 2^25` the scan query `SaltWire.stream entry aSeed (BitVec.ofNat 64 n)` is unread before
  scan `n` (`7.8.5.6.5`).
* **§2 (`7.8.5.6`)**: `expect_fiber_unread`, proving by a coordinate-XOR involution on
  `D → BitVec 256` that on any transcript fiber invariant under an unread coordinate `q₀ : D`,
  the fiber expectation equals the fiber expectation of the uniform mean over `a : BitVec 256`
  at `Function.update h q₀ a`.
* **§3 (`7.8.5.2`, `7.8.5.6`, `7.8.6.7`)**: `fiber_skip_le`, `fiber_fresh_le`, and
  `fiber_shared_le`, lifting `Uniform2752.PhysSelect.{skip_le, fresh_le, shared_le}` onto every
  transcript fiber at an unread scan coordinate `q₀ : D`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest.SaltWire (stream seed message block stream_eq stream_injective seed_ne)
open Uniform2752.Digest (Place Mark acceptance lastMax)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.PhysSelect (strat skip_le fresh_le shared_le)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open ShrincsGolfCandidate.Match (pr)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-! ## 1. Unread scan coordinate before scan `n` (`7.8.5.6.5`, `7.8.5.6.5.1`) -/

/-- Every query issued before scan `n` is either an earlier scan `< n`, the seed query, or has
unpacked first word different from `3` (`SignerPhysicalCalls2752.md` §1). -/
def BeforeScan (entry : MachineState) (aSeed : BitVec 256) (n : ℕ) (q : Query) : Prop :=
  (∃ k < n, q = stream entry aSeed (BitVec.ofNat 64 k)) ∨
    q = seed entry ∨ unpackWord q.2 0 ≠ 3

/-- All queries in an issued list satisfy `BeforeScan entry aSeed n`. -/
def BeforeScanList (entry : MachineState) (aSeed : BitVec 256) (n : ℕ) (qs : List Query) : Prop :=
  ∀ q ∈ qs, BeforeScan entry aSeed n q

theorem beforeScanList_nil (entry : MachineState) (aSeed : BitVec 256) (n : ℕ) :
    BeforeScanList entry aSeed n [] :=
  fun _ h => absurd h (List.not_mem_nil _)

theorem beforeScanList_append {entry : MachineState} {aSeed : BitVec 256} {n : ℕ}
    {xs ys : List Query} (hx : BeforeScanList entry aSeed n xs)
    (hy : BeforeScanList entry aSeed n ys) :
    BeforeScanList entry aSeed n (xs ++ ys) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact hx q h
  · exact hy q h

theorem beforeScanList_mono {entry : MachineState} {aSeed : BitVec 256} {n m : ℕ} (hnm : n ≤ m)
    {qs : List Query} (h : BeforeScanList entry aSeed n qs) :
    BeforeScanList entry aSeed m qs := by
  intro q hq
  rcases h q hq with ⟨k, hk, eq⟩ | hseed | hword
  · exact Or.inl ⟨k, Nat.lt_of_lt_of_le hk hnm, eq⟩
  · exact Or.inr (Or.inl hseed)
  · exact Or.inr (Or.inr hword)

/-- Single scan-step enlargement `n → n + 1`: appending the scan-`n` stream query and any
non-message-tag continuation (`unpackWord q.2 0 ≠ 3`) preserves `BeforeScanList` (`7.8.5.6.5.1`). -/
theorem beforeScanList_step {entry : MachineState} {aSeed : BitVec 256} {n : ℕ}
    {prev rest : List Query} (hp : BeforeScanList entry aSeed n prev)
    (hr : ∀ q ∈ rest, unpackWord q.2 0 ≠ 3) :
    BeforeScanList entry aSeed (n + 1)
      (prev ++ (stream entry aSeed (BitVec.ofNat 64 n) :: rest)) := by
  refine beforeScanList_append (beforeScanList_mono (Nat.le_succ n) hp) ?_
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact Or.inl ⟨n, Nat.lt_succ_self n, rfl⟩
  · exact Or.inr (Or.inr (hr q hmem))

/-- Concatenating the issued lists across startup and `n` scan steps by induction on `n`
(`7.8.5.6.5.1.5`). -/
theorem beforeScanList_induction (entry : MachineState) (aSeed : BitVec 256)
    (startup : List Query) (rest : ℕ → List Query)
    (hstart : ∀ q ∈ startup, q = seed entry ∨ unpackWord q.2 0 ≠ 3)
    (hrest : ∀ k, ∀ q ∈ rest k, unpackWord q.2 0 ≠ 3) :
    ∀ n, BeforeScanList entry aSeed n
      (startup ++ (List.range n).flatMap fun k =>
        stream entry aSeed (BitVec.ofNat 64 k) :: rest k) := by
  intro n
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    intro q hq
    exact Or.inr (hstart q hq)
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    exact beforeScanList_step ih (hrest n)

/-- For `n < 2^25`, the current scan query `stream entry aSeed (BitVec.ofNat 64 n)` does not
satisfy `BeforeScan entry aSeed n` (using `SaltWire.stream_injective` and `SaltWire.seed_ne`,
`7.8.5.6.5`). -/
theorem scan_not_before (entry : MachineState) (aSeed : BitVec 256) {n : ℕ} (hn : n < 2^25) :
    ¬ BeforeScan entry aSeed n (stream entry aSeed (BitVec.ofNat 64 n)) := by
  rintro (⟨k, hk, heq⟩ | hseed | hword)
  · have hinj := stream_injective (fuel := 2^25) (by decide) entry aSeed
      (a₁ := ⟨n, hn⟩) (a₂ := ⟨k, hk.trans hn⟩) heq
    have : n = k := congrArg Fin.val hinj
    omega
  · rw [stream_eq] at hseed
    exact seed_ne entry _ hseed
  · apply hword
    rw [stream_eq]
    unfold message block
    exact ShrincsGolfCandidate.S2795.Wire.query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)

/-- Corollary: if the issued transcript list `qs` satisfies `BeforeScanList entry aSeed n qs`
with `n < 2^25`, then the current scan query has not been read yet. -/
theorem scan_not_mem_before {entry : MachineState} {aSeed : BitVec 256} {n : ℕ} (hn : n < 2^25)
    {qs : List Query} (hqs : BeforeScanList entry aSeed n qs) :
    stream entry aSeed (BitVec.ofNat 64 n) ∉ qs :=
  fun hmem => scan_not_before entry aSeed hn (hqs _ hmem)

/-! ## 2. Product-table transcript fiber conditioning (`7.8.5.6`) -/

private def xorCoord {D : Finset Query} (q₀ : D) (b : BitVec 256) :
    (D → BitVec 256) ≃ (D → BitVec 256) where
  toFun h := Function.update h q₀ (h q₀ ^^^ b)
  invFun h := Function.update h q₀ (h q₀ ^^^ b)
  left_inv h := by
    funext q
    by_cases hq : q = q₀
    · subst hq
      simp only [Function.update_self]
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · simp only [Function.update_of_ne hq]
  right_inv h := by
    funext q
    by_cases hq : q = q₀
    · subst hq
      simp only [Function.update_self]
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · simp only [Function.update_of_ne hq]

private def xorBitVec (x : BitVec 256) : BitVec 256 ≃ BitVec 256 where
  toFun b := x ^^^ b
  invFun b := x ^^^ b
  left_inv b := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv b := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- On any transcript fiber `τ h = c` invariant under an unread coordinate `q₀ : D`, the fiber
expectation equals the fiber expectation of the uniform mean over `a : BitVec 256` at
`Function.update h q₀ a` (`7.8.5.6`). -/
theorem expect_fiber_unread {D : Finset Query} {T : Type}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D)
    (hinv : ∀ h a, τ h = c ↔ τ (Function.update h q₀ a) = c)
    (f : (D → BitVec 256) → ℝ) :
    (𝔼 h : D → BitVec 256, if τ h = c then f h else 0) =
      𝔼 h : D → BitVec 256,
        if τ h = c then (𝔼 a : BitVec 256, f (Function.update h q₀ a)) else 0 := by
  have hstep : ∀ b : BitVec 256,
      (𝔼 h : D → BitVec 256, if τ h = c then f h else 0) =
        𝔼 h : D → BitVec 256,
          if τ h = c then f (Function.update h q₀ (h q₀ ^^^ b)) else 0 := by
    intro b
    refine (Fintype.expect_equiv (xorCoord q₀ b)
      (fun h => if τ (xorCoord q₀ b h) = c then f (xorCoord q₀ b h) else 0)
      (fun h => if τ h = c then f h else 0) (fun _ => rfl)).symm.trans ?_
    refine Finset.expect_congr rfl fun h _ => ?_
    change (if τ (Function.update h q₀ (h q₀ ^^^ b)) = c
      then f (Function.update h q₀ (h q₀ ^^^ b)) else 0) = _
    rw [if_congr (hinv h (h q₀ ^^^ b)).symm rfl rfl]
  calc
    (𝔼 h : D → BitVec 256, if τ h = c then f h else 0)
        = 𝔼 _ : BitVec 256, (𝔼 h : D → BitVec 256, if τ h = c then f h else 0) :=
          (Fintype.expect_const _).symm
    _ = 𝔼 b : BitVec 256, 𝔼 h : D → BitVec 256,
          if τ h = c then f (Function.update h q₀ (h q₀ ^^^ b)) else 0 :=
          Finset.expect_congr rfl fun b _ => hstep b
    _ = 𝔼 h : D → BitVec 256, 𝔼 b : BitVec 256,
          if τ h = c then f (Function.update h q₀ (h q₀ ^^^ b)) else 0 :=
          Finset.expect_comm
    _ = 𝔼 h : D → BitVec 256,
          if τ h = c then (𝔼 a : BitVec 256, f (Function.update h q₀ a)) else 0 := by
          refine Finset.expect_congr rfl fun h _ => ?_
          by_cases hc : τ h = c
          · simp only [if_pos hc]
            exact Fintype.expect_equiv (xorBitVec (h q₀))
              (fun b => f (Function.update h q₀ (h q₀ ^^^ b)))
              (fun a => f (Function.update h q₀ a)) (fun _ => rfl)
          · simp [hc]

/-! ## 3. Lifting `PhysSelect` mode probabilities to transcript fibers (`7.8.5.2`, `7.8.5.6`) -/

private theorem fiber_pred_le {D : Finset Query} {T : Type}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D)
    (hinv : ∀ h a, τ h = c ↔ τ (Function.update h q₀ a) = c)
    (P : BitVec 256 → Prop) (bound : ℝ) (hP : pr P ≤ bound) :
    (𝔼 h : D → BitVec 256, if τ h = c ∧ P (h q₀) then (1 : ℝ) else 0) ≤
      (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) * bound := by
  have heq : (𝔼 h : D → BitVec 256, if τ h = c ∧ P (h q₀) then (1 : ℝ) else 0) =
      𝔼 h : D → BitVec 256, if τ h = c then (if P (h q₀) then (1 : ℝ) else 0) else 0 := by
    refine Finset.expect_congr rfl fun h _ => ?_
    by_cases hc : τ h = c <;> simp [hc]
  rw [heq, expect_fiber_unread τ c q₀ hinv (fun h => if P (h q₀) then (1 : ℝ) else 0)]
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun h _ => ?_
  by_cases hc : τ h = c
  · simp only [if_pos hc, one_mul, Function.update_self]
    exact hP
  · simp [hc]

/-- Fiber skip probability bound at an unread scan coordinate `q₀` (`7.8.5.2`, `7.8.5.6`). -/
theorem fiber_skip_le {D : Finset Query} {T : Type}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D)
    (hinv : ∀ h a, τ h = c ↔ τ (Function.update h q₀ a) = c)
    (mark : Mark) (fs : History Place) :
    (𝔼 h : D → BitVec 256,
      if τ h = c ∧ Uniform2752.PhysSelect.kind mark fs (h q₀) = .skip then (1 : ℝ) else 0) ≤
      (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
        ((1 - acceptance + fs.length * lastMax : ℚ) : ℝ) :=
  fiber_pred_le τ c q₀ hinv _ _ (skip_le mark fs)

/-- Fiber fresh-width probability bound at an unread scan coordinate `q₀` (`7.8.5.6`). -/
theorem fiber_fresh_le {D : Finset Query} {T : Type}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D)
    (hinv : ∀ h a, τ h = c ↔ τ (Function.update h q₀ a) = c)
    (mark : Mark) (fs : History Place) (w : Width) :
    (𝔼 h : D → BitVec 256,
      if τ h = c ∧ Uniform2752.PhysSelect.kind mark fs (h q₀) = .fresh w then (1 : ℝ) else 0) ≤
      (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
        ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ) :=
  fiber_pred_le τ c q₀ hinv _ _ (fresh_le mark fs w)

/-- Fiber shared-stratum probability bound (joint across widths) at an unread scan coordinate `q₀`
(`7.8.5.6`, `7.8.6.7`). -/
theorem fiber_shared_le {D : Finset Query} {T : Type}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D)
    (hinv : ∀ h a, τ h = c ↔ τ (Function.update h q₀ a) = c)
    (mark : Mark) (fs : History Place) (i : ℕ) :
    (𝔼 h : D → BitVec 256,
      if τ h = c ∧ ∃ w, Uniform2752.PhysSelect.kind mark fs (h q₀) = .shared i w
      then (1 : ℝ) else 0) ≤
      (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
        ((fs.length * strat i : ℚ) : ℝ) :=
  fiber_pred_le τ c q₀ hinv _ _ (shared_le mark fs i)

#print axioms beforeScanList_nil
#print axioms beforeScanList_append
#print axioms beforeScanList_mono
#print axioms beforeScanList_step
#print axioms beforeScanList_induction
#print axioms scan_not_before
#print axioms scan_not_mem_before
#print axioms expect_fiber_unread
#print axioms fiber_skip_le
#print axioms fiber_fresh_le
#print axioms fiber_shared_le

end
end Alias29.U2752.LogCap.Price
