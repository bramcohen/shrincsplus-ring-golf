import ReaderInstalledZeros2752
import ReaderKernelMatch2752

/-! # Deep-zero quarter-base involution `Φ_S` and Eqs. (1)–(2) (K1 / Risk #6)

Provides:
* `zeroMenu`, `deepZeros`, `deepZeros_mask`: `Z_p(S, mask h)` depending only on `S` and `PM.mask h`.
* `cellSwap`, `cellSwap_involutive`, `cellSwap_off_quarter`: exact cell involution on `↥D`
  swapping `tupleCells book p (zeroMenu p) j ↔ tupleCells book p (Z p) j` across all `(p, j)`.
* `phiShift`, `phiShift_mask`, `phiShift_involutive`, `phiShiftEquiv`, `phiShift_off_quarter`,
  `phiShift_at_zero`, and `fresh_card_eq`: exact table involution `Φ_S : Equiv.Perm (Tables D)`
  fixing `PM.mask`, upper trees, `Deep`, `request`, `Salt`, and `F_msg`, proving Eqs. (1)–(2)
  cardinality invariance across all seeds `S` (`1.1.1.13.1–2`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.QuarterShift
open Finset ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.Contest (extend)
open Uniform2752.Reader.PM (Sites Nonces Zeros siteIndex packets valid_packet tupleCells Tab mask)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
  (isQuarter packed position_inj ring_inj)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (U locator)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (Tables)
open scoped Classical
noncomputable section

/-- Zero-base menu `(0, 0)` matching `ReaderFocusedPrepared2752.zeroMenu`. -/
def zeroMenu (p : P) : Zeros p := fun _ => (0, 0)

/-- Deep-derived quarter zeros `Z_p(S, mask h)` depending only on `S` and `PM.mask h`. -/
def deepZeros (D : Finset Query) (S : Loc → BitVec 256) (h : Tables D) (p : P) : Zeros p :=
  fun i =>
    let u := U S (extend D ∅ (mask h))
    let pair := locator (widen (packed p)) (siteIndex p i)
    (u pair.1, u pair.2)

theorem deepZeros_mask (D : Finset Query) (S : Loc → BitVec 256) (h₁ h₂ : Tables D)
    (hm : mask h₁ = mask h₂) :
    deepZeros D S h₁ = deepZeros D S h₂ := by
  funext p i
  simp only [deepZeros, hm]

section CellSwap
variable {D : Finset Query} (book : ∀ r, isQuarter r → ringQuery r ∈ D)

/-- Pairwise disjointness across `(p, j)` for any two zero assignments `x₁, x₂`. -/
theorem tupleCells_inj_pj {p₁ p₂ : P} {x₁ : Zeros p₁} {x₂ : Zeros p₂}
    {j₁ : Nonces p₁} {j₂ : Nonces p₂}
    (h : tupleCells book p₁ x₁ j₁ = tupleCells book p₂ x₂ j₂) :
    (⟨p₁, j₁⟩ : Σ p : P, Nonces p) = ⟨p₂, j₂⟩ := by
  have hring : packets p₁ x₁ j₁ = packets p₂ x₂ j₂ :=
    ring_inj (congrArg Subtype.val h)
  have hpos : widen (packed p₁) = widen (packed p₂) :=
    congrArg Ring.p hring
  have hp : p₁ = p₂ := position_inj hpos
  subst hp
  have hs : j₁.1 = j₂.1 := Fin.ext (congrArg (fun r : Ring => r.site.val) hring)
  have hn : j₁.2 = j₂.2 := congrArg Ring.nonce hring
  exact Sigma.ext rfl (heq_of_eq (Prod.ext hs hn))

/-- Pointwise cell involution on `↥D` swapping `q₀(p, j) ↔ q_Z(p, j)` for all `(p, j)`. -/
def cellSwap (Z : ∀ p : P, Zeros p) (q : ↥D) : ↥D :=
  if h0 : ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (zeroMenu pj.1) pj.2 = q then
    let pj := Classical.choose h0
    tupleCells book pj.1 (Z pj.1) pj.2
  else if hS : ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (Z pj.1) pj.2 = q then
    let pj := Classical.choose hS
    tupleCells book pj.1 (zeroMenu pj.1) pj.2
  else q

theorem cellSwap_at_zero (Z : ∀ p : P, Zeros p) (p : P) (j : Nonces p) :
    cellSwap book Z (tupleCells book p (zeroMenu p) j) = tupleCells book p (Z p) j := by
  have h0 : ∃ pj : Σ p' : P, Nonces p',
      tupleCells book pj.1 (zeroMenu pj.1) pj.2 = tupleCells book p (zeroMenu p) j :=
    ⟨⟨p, j⟩, rfl⟩
  rw [cellSwap, dif_pos h0]
  have heq : Classical.choose h0 = ⟨p, j⟩ :=
    tupleCells_inj_pj book (Classical.choose_spec h0)
  rw [heq]

theorem cellSwap_at_Z (Z : ∀ p : P, Zeros p) (p : P) (j : Nonces p) :
    cellSwap book Z (tupleCells book p (Z p) j) = tupleCells book p (zeroMenu p) j := by
  by_cases h0 : ∃ pj : Σ p' : P, Nonces p',
      tupleCells book pj.1 (zeroMenu pj.1) pj.2 = tupleCells book p (Z p) j
  · have heq : Classical.choose h0 = ⟨p, j⟩ :=
      tupleCells_inj_pj book (Classical.choose_spec h0)
    have hsame : tupleCells book p (zeroMenu p) j = tupleCells book p (Z p) j := by
      have hspec := Classical.choose_spec h0
      rwa [heq] at hspec
    rw [← hsame, cellSwap_at_zero, ← hsame]
  · have hS : ∃ pj : Σ p' : P, Nonces p',
        tupleCells book pj.1 (Z pj.1) pj.2 = tupleCells book p (Z p) j :=
      ⟨⟨p, j⟩, rfl⟩
    rw [cellSwap, dif_neg h0, dif_pos hS]
    have heq : Classical.choose hS = ⟨p, j⟩ :=
      tupleCells_inj_pj book (Classical.choose_spec hS)
    rw [heq]

theorem cellSwap_involutive (Z : ∀ p : P, Zeros p) : Function.Involutive (cellSwap book Z) := by
  intro q
  by_cases h0 : ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (zeroMenu pj.1) pj.2 = q
  · rcases h0 with ⟨⟨p, j⟩, rfl⟩
    rw [cellSwap_at_zero, cellSwap_at_Z]
  · by_cases hS : ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (Z pj.1) pj.2 = q
    · rcases hS with ⟨⟨p, j⟩, rfl⟩
      rw [cellSwap_at_Z, cellSwap_at_zero]
    · simp only [cellSwap, dif_neg h0, dif_neg hS]

theorem cellSwap_off_quarter (Z : ∀ p : P, Zeros p) (q : ↥D)
    (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val) :
    cellSwap book Z q = q := by
  have h0 : ¬ ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (zeroMenu pj.1) pj.2 = q := by
    rintro ⟨⟨p, j⟩, hj⟩
    exact off ⟨packets p (zeroMenu p) j, valid_packet p (zeroMenu p) j, congrArg Subtype.val hj⟩
  have hS : ¬ ∃ pj : Σ p : P, Nonces p, tupleCells book pj.1 (Z pj.1) pj.2 = q := by
    rintro ⟨⟨p, j⟩, hj⟩
    exact off ⟨packets p (Z p) j, valid_packet p (Z p) j, congrArg Subtype.val hj⟩
  simp only [cellSwap, dif_neg h0, dif_neg hS]

theorem cellSwap_keeps_quarter (Z : ∀ p : P, Zeros p) (q : ↥D)
    (quarter : ∃ r, isQuarter r ∧ ringQuery r = q.val) :
    ∃ r, isQuarter r ∧ ringQuery r = (cellSwap book Z q).val := by
  by_contra off
  have same := cellSwap_off_quarter book Z (cellSwap book Z q) off
  rw [cellSwap_involutive book Z q] at same
  obtain ⟨r, ok, enc⟩ := quarter
  exact off ⟨r, ok, enc.trans (congrArg Subtype.val same)⟩

end CellSwap

/-! ## Deep-zero quarter-base table involution `Φ_S` -/

section PhiShift
variable (D : Finset Query) (book : ∀ r, isQuarter r → ringQuery r ∈ D)
  (S : Loc → BitVec 256)

/-- `Φ_S : Tables D → Tables D` swapping `q₀(p, j) ↔ q_S(h, p, j)` at every `(p, j)`. -/
def phiShift (h : Tables D) : Tables D :=
  fun q => h (cellSwap book (deepZeros D S h) q)

theorem phiShift_mask (h : Tables D) :
    mask (phiShift D book S h) = mask h := by
  funext q
  unfold mask
  by_cases hq : ∃ r, isQuarter r ∧ ringQuery r = q.val
  · rw [if_pos hq, if_pos hq]
  · rw [if_neg hq, if_neg hq]
    unfold phiShift
    rw [cellSwap_off_quarter book (deepZeros D S h) q hq]

theorem phiShift_deepZeros (h : Tables D) :
    deepZeros D S (phiShift D book S h) = deepZeros D S h :=
  deepZeros_mask D S _ _ (phiShift_mask D book S h)

theorem phiShift_involutive : Function.Involutive (phiShift D book S) := by
  intro h
  funext q
  unfold phiShift
  rw [phiShift_deepZeros D book S h, cellSwap_involutive book (deepZeros D S h) q]

/-- Exact permutation `Φ_S : Equiv.Perm (Tables D)`. -/
def phiShiftEquiv : Equiv.Perm (Tables D) :=
  (phiShift_involutive D book S).toPerm

theorem phiShift_off_quarter (h : Tables D) (q : ↥D)
    (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val) :
    phiShift D book S h q = h q := by
  unfold phiShift
  rw [cellSwap_off_quarter book (deepZeros D S h) q off]

theorem phiShift_at_zero (h : Tables D) (p : P) (j : Nonces p) :
    phiShift D book S h (tupleCells book p (zeroMenu p) j) =
      h (tupleCells book p (deepZeros D S h p) j) := by
  unfold phiShift
  rw [cellSwap_at_zero]

/-- Restore the original zero-base quarter coordinates after changing the deep inputs. -/
def realignAfterDeep (S' : Loc → BitVec 256) (before after : Tables D) : Tables D :=
  phiShift D book S' (fun q => after (cellSwap book (deepZeros D S before) q))

theorem realignAfterDeep_off_quarter (S' : Loc → BitVec 256) (before after : Tables D) (q : ↥D)
    (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val) : realignAfterDeep D book S S' before after q = after q := by
  unfold realignAfterDeep
  exact (phiShift_off_quarter D book S' _ q off).trans
    (congrArg after (cellSwap_off_quarter book (deepZeros D S before) q off))

theorem realignAfterDeep_mask (S' : Loc → BitVec 256) (before after : Tables D) :
    mask (realignAfterDeep D book S S' before after) = mask after := by
  funext q
  unfold mask
  by_cases quarter : ∃ r, isQuarter r ∧ ringQuery r = q.val
  · simp only [if_pos quarter]
  · simp only [if_neg quarter]
    exact realignAfterDeep_off_quarter D book S S' before after q quarter

theorem realignAfterDeep_normalized_quarter (S' : Loc → BitVec 256) (before after : Tables D)
    (agree : ∀ q : ↥D, (∃ r, isQuarter r ∧ ringQuery r = q.val) → after q = before q)
    (q : ↥D) (hi : ∃ r, isQuarter r ∧ ringQuery r = q.val) :
    phiShift D book S' (realignAfterDeep D book S S' before after) q = phiShift D book S before q := by
  let normalized := fun r => after (cellSwap book (deepZeros D S before) r)
  have restore : phiShift D book S' (realignAfterDeep D book S S' before after) = normalized :=
    phiShift_involutive D book S' normalized
  exact (congrFun restore q).trans (agree _ (cellSwap_keeps_quarter book _ q hi))

/-- Undo the realignment once the off-quarter table has been restored. -/
theorem realignAfterDeep_restore (S' : Loc → BitVec 256) (before after restored : Tables D)
    (kept : ∀ q : ↥D, (∃ r, isQuarter r ∧ ringQuery r = q.val) → after q = before q)
    (restoreOff : ∀ q : ↥D, (¬ ∃ r, isQuarter r ∧ ringQuery r = q.val) → restored q = before q)
    (restoreQuarter : ∀ q : ↥D, (∃ r, isQuarter r ∧ ringQuery r = q.val) →
      restored q = realignAfterDeep D book S S' before after q) :
    realignAfterDeep D book S' S (realignAfterDeep D book S S' before after) restored = before := by
  let aligned := realignAfterDeep D book S S' before after
  let result := realignAfterDeep D book S' S aligned restored
  apply (phiShift_involutive D book S).injective
  change phiShift D book S result = phiShift D book S before
  funext q
  by_cases quarter : ∃ r, isQuarter r ∧ ringQuery r = q.val
  · exact (realignAfterDeep_normalized_quarter D book S' S aligned restored restoreQuarter q quarter).trans
      (realignAfterDeep_normalized_quarter D book S S' before after kept q quarter)
  · rw [phiShift_off_quarter D book S result q quarter, phiShift_off_quarter D book S before q quarter]
    exact (realignAfterDeep_off_quarter D book S' S aligned restored q quarter).trans (restoreOff q quarter)

theorem realignAfterDeep_placed_word (S' : Loc → BitVec 256) (before after : Tables D)
    (p : P) (j : Nonces p) :
    realignAfterDeep D book S S' before after (tupleCells book p (deepZeros D S' after p) j) =
      after (tupleCells book p (deepZeros D S before p) j) := by
  let aligned := realignAfterDeep D book S S' before after
  have zeros := deepZeros_mask D S' aligned after (realignAfterDeep_mask D book S S' before after)
  have placed := phiShift_at_zero D book S' aligned p j
  rw [zeros] at placed
  rw [← placed]
  let normalized := fun r => after (cellSwap book (deepZeros D S before) r)
  have restore : phiShift D book S' aligned = normalized := phiShift_involutive D book S' normalized
  rw [restore]
  change after (cellSwap book (deepZeros D S before) (tupleCells book p (zeroMenu p) j)) = _
  rw [cellSwap_at_zero]

/-- Eqs. (1)–(2) cardinality invariance: for any Boolean predicate `decZero : Tables D → Bool`,
`Φ_S` preserves the exact fibre size `{h : Tables D // decZero (Φ_S h) = l}` for every seed `S`. -/
theorem fresh_card_eq (decZero : Tables D → Bool) (l : Bool) :
    Fintype.card {h : Tables D // decZero (phiShift D book S h) = l} =
      Fintype.card {h₀ : Tables D // decZero h₀ = l} :=
  Fintype.card_congr ((phiShiftEquiv D book S).subtypeEquiv fun _ => Iff.rfl)

end PhiShift

#print axioms deepZeros_mask
#print axioms tupleCells_inj_pj
#print axioms cellSwap_involutive
#print axioms cellSwap_off_quarter
#print axioms cellSwap_keeps_quarter
#print axioms phiShift_mask
#print axioms phiShift_involutive
#print axioms phiShift_off_quarter
#print axioms phiShift_at_zero
#print axioms realignAfterDeep_off_quarter
#print axioms realignAfterDeep_mask
#print axioms realignAfterDeep_normalized_quarter
#print axioms realignAfterDeep_restore
#print axioms realignAfterDeep_placed_word
#print axioms fresh_card_eq

end
end Uniform2752.Reader.QuarterShift
