import Uniform2752NonceInstalledPosterior
import Uniform2752NonceFocusedInput
import Uniform2752NonceAwayVector
import ReaderPosteriorPaid2752
import Uniform2752NonceOwnerStart

/-! The ordered owner reads agree with the canonical paid block. See ReaderJointCarrier2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.U2752.MaskClasses (row2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.Contest (extend)
open _root_.Uniform2752.Reuse.Mask (Addr layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows (J_HT3 Uo₀ endpoint endpoint_fixed fullBlock leaves ownerCarry stop top_fixed)
open _root_.Uniform2752.Reader.PM (Nonces quarter_book packets mask tupleCells)
open _root_.Uniform2752.Reader.QuarterShift
  (deepZeros phiShift_off_quarter phiShift_at_zero zeroMenu)
open _root_.Uniform2752.Reader.ConcreteKernel.UpperNormalization
  (EndpointIndex canonicalEquiv canonical_unclassified endpointAt endpointClass)
open _root_.Uniform2752.Reader.FocusedOwner (E focus)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (At at_iff first on_row reads zeroExit)
open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidBase)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt)
open _root_.Uniform2752.Reader.PlaceLayers (idxL treesL)
open Uniform2754.Calls.Wire (Ring widen)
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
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
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

theorem deepZeros_eq_ordinary {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (s : SeedWords) (h : Tables D) (p : P) :
    deepZeros D s h p = ordinaryZeros s (extend D ∅ h) p := by
  let H := extend D ∅ h
  have labels : U s H = U s (extend D ∅ (mask h)) :=
    labels_eq s H (extend D ∅ (mask h)) (by
      intro l _ _
      let c := (l, operands (U s H) l)
      have mem : deepQuery c ∈ D := hb (_root_.Alias29.U2754.Images.Bank.included rfl)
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

private theorem public_off_quarter {p : P} {q : Query} (isPublic : publicAt p q) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  rintro ⟨r, _, rfl⟩
  have word : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
    exact ring_low r
  rcases isPublic.1.2.1 with low | low <;> omega

private theorem allowed_shape {p : P} (L : Width.Labels (width p) Alphabet)
    (x : Snapshot p) {q : Query} (on : allowed L x q) :
    publicAt p q ∨ lowAt p q ∨ ∃ j : Nonces p, q = ringQuery (packets p (canonical p) j) := by
  rcases on with isPublic | ⟨o, t, i, k, _, rfl⟩
  · exact .inl isPublic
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

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)

theorem normalizedShift_splice_on_row (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256)
    (q : ↥(domain a Q)) {v : Addr} (row : row2752 q.val = some v) :
    spliceMsg (normalizedShift a Q raw s h) dummy q = shift a Q s h q := by
  rw [spliceMsg, dif_neg (row_off_msg row)]
  exact canonical_unclassified (bank a Q) raw (shift a Q s h) q (row_unclassified row)

theorem normalizedSpliced_endpoint (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (e : EndpointIndex) :
    spliceMsg (normalizedShift a Q raw s h) dummy (endpointAt (bank a Q) e) =
      feedAt raw (extend (domain a Q) ∅ h) (endpointClass e) := by
  have fixed : endpointAt (bank a Q) e ∈ (layoutDeep (domain a Q)).fixed :=
    endpoint_fixed (bank a Q) e.1.val e.2.1.val e.1.isLt e.2.2.1 e.2.2.2
  rw [spliceMsg, dif_neg (fixed_off_msg _ fixed)]
  exact normalizedShift_endpoint a Q raw h s e

theorem paid_treeNumber_lt (p : P) (l : Layer) :
    treeNumber p l < treesL (layerNumber l).val := by
  have branch := p.2.1.isLt
  have suffix := p.2.2.1.isLt
  have top := p.2.2.2.isLt
  cases l <;> simp [treeNumber, treesL, layerNumber] <;> omega

theorem normalizedSpliced_top_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (i : Fin (leaves 3)) (j : Fin 3) :
    spliceMsg (normalizedShift a Q raw s h) dummy (endpoint (bank a Q) 3 0 i j) =
      feedAt raw (extend (domain a Q) ∅ h) (idxL 3 0 i.val (19+j.val) (stop 3)) :=
  normalizedSpliced_endpoint a Q raw h s dummy ⟨3, 0, i, j⟩

theorem normalizedSpliced_lower_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (p : P) (l : Layer)
    (i : Fin (leaves (layerNumber l).val)) (j : Fin 3) :
    let L := (layerNumber l).val
    let n := treeNumber p l
    spliceMsg (normalizedShift a Q raw s h) dummy (endpoint (bank a Q) L n i j) =
      feedAt raw (extend (domain a Q) ∅ h) (idxL L n i.val (18+L%2+j.val) (stop L)) :=
  normalizedSpliced_endpoint a Q raw h s dummy
    ⟨(layerNumber l).castSucc, ⟨treeNumber p l, paid_treeNumber_lt p l⟩, i, j⟩

theorem normalizedSpliced_top_block (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (actual : Hash)
    (agree : ∀ q, Direct q → actual q = extend (domain a Q) ∅ h q)
    (j : J_HT3 (domain a Q)) :
    spliceMsg (normalizedShift a Q raw s h) dummy j.val = actual j.val.val := by
  rw [spliceMsg, dif_neg (fixed_off_msg _ (top_fixed j))]
  exact normalizedShift_direct_read a Q raw h s actual agree j.val (top_block_direct a Q j)

theorem normalizedSpliced_lower_block (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (actual : Hash)
    (agree : ∀ q, Direct q → actual q = extend (domain a Q) ∅ h q) (p : P) (l : Layer) :
    fullBlock (fun j : PaidCell (domain a Q) p l =>
      spliceMsg (normalizedShift a Q raw s h) dummy j.val) actual := by
  intro j
  rw [spliceMsg, dif_neg (row_off_msg j.property)]
  exact normalizedShift_paid_block a Q raw h s actual agree p l j

private theorem normalizedSpliced_nonquarter_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256)
    (q : Query) (one : q.1 = 0) {v : Addr} (row : row2752 q = some v)
    (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q) :
    extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy) q =
      extend (domain a Q) ∅ h q := by
  have mem := bank a Q (_root_.Alias29.U2754.Images.Bank.included one)
  let d : ↥(domain a Q) := ⟨q, mem⟩
  have same : shift a Q s h d = h d :=
    phiShift_off_quarter (domain a Q) (quarter_book (bank a Q)) s h d off
  have word := normalizedShift_splice_on_row a Q raw h s dummy d row
  simpa [extend, mem, d] using word.trans same

theorem normalizedSpliced_public_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) {p : P}
    (q : Query) (isPublic : publicAt p q) :
    extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy) q =
      extend (domain a Q) ∅ h q :=
  normalizedSpliced_nonquarter_word a Q raw h s dummy q isPublic.1.1 isPublic.2
    (public_off_quarter isPublic)

theorem normalizedSpliced_low_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) {p : P}
    (r : Ring) (pos : r.p = widen (packed p)) (small : r.row = 0 ∨ r.degree.val < 7) :
    extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy) (ringQuery r) =
      extend (domain a Q) ∅ h (ringQuery r) :=
  normalizedSpliced_nonquarter_word a Q raw h s dummy (ringQuery r) rfl
    (ringRowAt r pos) (low_off_quarter ⟨r, pos, small, rfl⟩)

theorem normalizedSpliced_quarter_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) (p : P) (j : Nonces p) :
    extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy)
        (ringQuery (packets p (canonical p) j)) =
      extend (domain a Q) ∅ h (ringQuery (packets p (ordinaryZeros s (extend (domain a Q) ∅ h) p) j)) := by
  let d := tupleCells (quarter_book (bank a Q)) p (zeroMenu p) j
  let e := tupleCells (quarter_book (bank a Q)) p (ordinaryZeros s (extend (domain a Q) ∅ h) p) j
  have row : row2752 d.val = some (.leaf p) := ringRowAt (packets p (zeroMenu p) j) rfl
  have shifted := phiShift_at_zero (domain a Q) (quarter_book (bank a Q)) s h p j
  rw [deepZeros_eq_ordinary (bank a Q) s h p] at shifted
  have moved : shift a Q s h d = h e := shifted
  have word := normalizedShift_splice_on_row a Q raw h s dummy d row
  change extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy) d.val =
    extend (domain a Q) ∅ h e.val
  simpa [extend, d.property, e.property] using word.trans moved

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
  have atWord (u : Query) (one : u.1 = 0) (row : row2752 u = some (.leaf p))
      (kept : E p u) : G u = extend (domain a Q) ∅ Y u := by
    have mem := bank a Q (_root_.Alias29.U2754.Images.Bank.included one)
    let d : ↥(domain a Q) := ⟨u, mem⟩
    simpa [extend, mem, d] using paid_owner_at Y p d row kept
  change focused p (ordinaryZeros s H p) H q = G q
  rcases allowed_shape L x on with isPublic | low | ⟨j, rfl⟩
  · rw [focusedSame _ _ (.inl isPublic), atWord q isPublic.1.1 isPublic.2 (.inl (public_off_quarter isPublic))]
    exact (normalizedSpliced_public_word a Q raw h s dummy q isPublic).symm
  · obtain ⟨r, pos, small, rfl⟩ := low
    have keep : lowAt p (ringQuery r) := ⟨r, pos, small, rfl⟩
    rw [focusedSame _ _ (.inr keep),
      atWord _ rfl (ringRowAt r pos) (.inl (low_off_quarter keep))]
    exact (normalizedSpliced_low_word a Q raw h s dummy r pos small).symm
  · rw [focusedQuarter,
      atWord _ rfl (ringRowAt (packets p (canonical p) j) rfl) (.inr ⟨j, rfl⟩)]
    exact (normalizedSpliced_quarter_word a Q raw h s dummy p j).symm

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
#print axioms normalizedSpliced_endpoint
#print axioms paid_treeNumber_lt
#print axioms normalizedSpliced_top_word
#print axioms normalizedSpliced_lower_word
#print axioms normalizedSpliced_top_block
#print axioms normalizedSpliced_lower_block
#print axioms normalizedSpliced_public_word
#print axioms normalizedSpliced_low_word
#print axioms normalizedSpliced_quarter_word
#print axioms normalizedShift_focused_owner_reads
#print axioms normalizedShift_paid_owner_succeeds
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
