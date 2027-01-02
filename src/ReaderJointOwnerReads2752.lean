import Uniform2752NonceInstalledPosterior
import Uniform2752NonceFocusedInput
import Uniform2752NonceAwayVector
import ReaderPosteriorPaid2752
import Uniform2752NonceOwnerStart

/-! The ordered owner reads agree with the canonical paid block. See ReaderJointCarrier2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2752.MaskClasses (row2752)
open _root_.Alias29.U2754.Images (Bank RawTable)
open _root_.Alias29.Contest (extend)
open _root_.Uniform2752.Reuse.Mask (Addr layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows (Uo₀ ownerCarry)
open _root_.Uniform2752.Reader.PM (Nonces quarter_book packets mask tupleCells)
open _root_.Uniform2752.Reader.QuarterShift
  (deepZeros phiShift_off_quarter phiShift_at_zero zeroMenu)
open _root_.Uniform2752.Reader.ConcreteKernel.UpperNormalization
  (canonicalEquiv canonical_unclassified)
open _root_.Uniform2752.Reader.FocusedOwner (E focus)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (At at_iff first on_row reads zeroExit)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2754.Calls.Wire (widen)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low deepQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter packed ring_inj)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (U labels_eq mask_deep_query operands ordinaryZeros packet)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Alphabet Snapshot cell ringRowAt vectorAt width)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (allowed canonical checkedSome dependency focused focusedQuarter focusedSame lowAt observed publicAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (jointOwnerStartAt jointOwnerStartAt_of_lt)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk (Width)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] Bank.book

theorem deepZeros_eq_ordinary {D : Finset Query} (hb : Bank.book ⊆ D)
    (s : SeedWords) (h : Tables D) (p : P) :
    deepZeros D s h p = ordinaryZeros s (extend D ∅ h) p := by
  let H := extend D ∅ h
  have labels : U s H = U s (extend D ∅ (mask h)) :=
    labels_eq s H (extend D ∅ (mask h)) (by
      intro l _ _
      let c := (l, operands (U s H) l)
      have mem : deepQuery c ∈ D := hb (Bank.included rfl)
      change H (deepQuery c) = extend D ∅ (mask h) (deepQuery c)
      simpa [H, extend, mem] using (mask_deep_query h c mem).symm)
  funext i
  unfold deepZeros ordinaryZeros
  rw [← labels]

private theorem paid_owner_at {D : Finset Query} (y : Tables D) (p : P) (q : D)
    (row : row2752 q.val = some (.leaf p)) (kept : E p q.val) :
    _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun j => y ((layoutDeep D).leaf.block p j))) q.val = y q := by
  let j : (layoutDeep D).leaf.J p := ⟨q, row⟩
  change _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun k => y ((layoutDeep D).leaf.block p k)))
    ((layoutDeep D).leaf.block p j).val = y q
  rw [on_row]
  exact if_pos kept

private theorem low_off_quarter {p : P} {q : Query} (low : lowAt p q) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  obtain ⟨r, _, low, rfl⟩ := low
  rintro ⟨v, quarter, same⟩
  have eq : v = r := ring_inj same
  subst v
  rcases low with row | deg
  · have zero : r.row.val = 0 := congrArg Fin.val row
    have one := quarter.2.1
    omega
  · have seven := quarter.2.2
    omega

private theorem public_off_quarter {p : P} {q : Query} (public : publicAt p q) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  rintro ⟨r, _, rfl⟩
  have word : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
    exact ring_low r
  rcases public.1.2.1 with low | low <;> omega

private theorem allowed_shape {p : P} (L : Width.Labels (width p) Alphabet)
    (x : Snapshot p) {q : Query} (on : allowed L x q) :
    publicAt p q ∨ lowAt p q ∨ ∃ j : Nonces p, q = ringQuery (packets p (canonical p) j) := by
  rcases on with public | ⟨o, t, i, k, _, rfl⟩
  · exact .inl public
  unfold dependency
  by_cases early : t.val < 2
  · rw [dif_pos early]
    right
    left
    cases k with
    | none => exact ⟨_, rfl, .inl rfl, rfl⟩
    | some d =>
      refine ⟨_, ?_, .inr ?_, rfl⟩
      · rfl
      · change 6-d.val < 7
        omega
  · rw [dif_neg early]
    right
    cases k with
    | none => exact .inr ⟨cell o (Nat.le_of_not_lt early) i, rfl⟩
    | some d =>
      refine .inl ⟨_, ?_, .inr ?_, rfl⟩
      · rfl
      · change 6-d.val < 7
        omega

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ)

theorem normalizedShift_splice_on_row (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256)
    (q : ↥(domain a Q)) {v : Addr} (row : row2752 q.val = some v) :
    spliceMsg (normalizedShift a Q raw s h) dummy q = shift a Q s h q := by
  rw [spliceMsg, dif_neg (row_off_msg row)]
  exact canonical_unclassified (bank a Q) raw (shift a Q s h) q (row_unclassified row)

theorem normalizedShift_focused_owner_reads (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256)
    (p : P) (L : Width.Labels (width p) Alphabet) (x : Snapshot p)
    (q : Query) (on : allowed L x q) :
    let H := extend (domain a Q) ∅ h
    let Y := spliceMsg (normalizedShift a Q raw s h) dummy
    focused p (ordinaryZeros s H p) H q =
      _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun j => Y ((layoutDeep (domain a Q)).leaf.block p j))) q := by
  intro H Y
  let G := _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun j => Y ((layoutDeep (domain a Q)).leaf.block p j)))
  have unshifted (u : Query) (one : u.1 = 0) (row : row2752 u = some (.leaf p))
      (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = u)
      (kept : publicAt p u ∨ lowAt p u) : focused p (ordinaryZeros s H p) H u = G u := by
    let d : ↥(domain a Q) := ⟨u, bank a Q (Bank.included one)⟩
    have same : shift a Q s h d = h d :=
      phiShift_off_quarter (domain a Q) (quarter_book (bank a Q)) s h d off
    change focused p (ordinaryZeros s H p) H u =
      _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun j => Y ((layoutDeep (domain a Q)).leaf.block p j))) d.val
    rw [focusedSame _ _ kept, paid_owner_at Y p d row (.inl off)]
    change H u = spliceMsg (normalizedShift a Q raw s h) dummy d
    rw [normalizedShift_splice_on_row a Q raw h s dummy d row, same]
    simp [H, extend, d.property, d]
  rcases allowed_shape L x on with public | low | ⟨j, rfl⟩
  · exact unshifted q public.1.1 public.2 (public_off_quarter public) (.inl public)
  · have off := low_off_quarter low
    obtain ⟨r, pos, small, same⟩ := low
    apply unshifted q (by rw [same]; rfl) (by rw [same]; exact ringRowAt r pos) off
    exact .inr ⟨r, pos, small, same⟩
  · let d := tupleCells (quarter_book (bank a Q)) p (zeroMenu p) j
    have row : row2752 d.val = some (.leaf p) := ringRowAt (packets p (zeroMenu p) j) rfl
    have kept : E p d.val := .inr ⟨j, rfl⟩
    have shifted := phiShift_at_zero (domain a Q) (quarter_book (bank a Q)) s h p j
    rw [deepZeros_eq_ordinary (bank a Q) s h p] at shifted
    let e := tupleCells (quarter_book (bank a Q)) p (ordinaryZeros s H p) j
    change focused p (ordinaryZeros s H p) H (ringQuery (packets p (canonical p) j)) =
      _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p (fun k => Y ((layoutDeep (domain a Q)).leaf.block p k))) d.val
    rw [focusedQuarter, paid_owner_at Y p d row kept]
    change H e.val = spliceMsg (normalizedShift a Q raw s h) dummy d
    have moved : shift a Q s h d = h e := shifted
    rw [normalizedShift_splice_on_row a Q raw h s dummy d row, moved]
    simp [H, extend, e.property]

/-- Replay the checked owner hit into the paid first-exit predicate at the common start. -/
theorem normalizedShift_paid_owner_succeeds (input : Input legacy2752.sizes .sign)
    (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (dummy : ↥msgCoordinates → BitVec 256) (p : P) (k : Fin (2^64))
    (upper : Prop) (x : Snapshot p)
    (carry : k.val =
      (ownerCarry (bank a Q) (paidBase (bank a Q) input) p
        (spliceMsg (normalizedShift a Q raw s h) dummy)).val)
    (seen : observed p (ordinaryZeros s (extend (domain a Q) ∅ h) p)
      (extend (domain a Q) ∅ h) (jointOwnerStartAt input p k) upper = some x) :
    ¬ (Uo₀ (bank a Q) (paidBase (bank a Q) input)).W p
      (spliceMsg (normalizedShift a Q raw s h) dummy) := by
  let H := extend (domain a Q) ∅ h
  let Y := spliceMsg (normalizedShift a Q raw s h) dummy
  let c := ownerCarry (bank a Q) (paidBase (bank a Q) input) p Y
  let b := focusedEntry input p c
  let z := ordinaryZeros s H p
  let G := _root_.Uniform2752.Reader.Prep.Measure.Owner.extend p
    (focus E p (fun j => Y ((layoutDeep (domain a Q)).leaf.block p j)))
  have bound : k.val < _root_.Uniform2752.CountScreen.newCT 0 := carry.symm ▸ c.isLt
  have start : jointOwnerStartAt input p k = b :=
    (jointOwnerStartAt_of_lt input p k bound).trans (congrArg (focusedEntry input p) (Fin.ext carry))
  rw [start] at seen
  unfold observed at seen
  obtain ⟨i, ⟨atI, _, _, valid⟩, checked⟩ := checkedSome seen
  have keep (j : ℕ) (le : j ≤ i) (q : Query) (mem : q ∈ reads (focused p z H) b j) :
      focused p z H q = G q := by
    have on : allowed (vectorAt p z H) x q := by
      rw [← checked]
      exact valid j le q mem
    exact normalizedShift_focused_owner_reads a Q raw h s dummy p (vectorAt p z H) x q on
  have replay : At zeroExit G b i := (at_iff zeroExit keep).mp atI
  change ¬ (¬ (p = p ∧ first zeroExit G b))
  exact fun no => no ⟨rfl, i, replay⟩

#print axioms deepZeros_eq_ordinary
#print axioms normalizedShift_splice_on_row
#print axioms normalizedShift_focused_owner_reads
#print axioms normalizedShift_paid_owner_succeeds
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
