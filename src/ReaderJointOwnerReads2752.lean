import Uniform2752NonceInstalledPosterior
import Uniform2752NonceFocusedInput
import Uniform2752NonceAwayVector
import ReaderPosteriorPaid2752
import Uniform2752NonceOwnerStart
import ReaderPaidOwnerWords2752
import Uniform2752NonceCarryCongruence

/-! The ordered owner reads agree with the canonical paid block. See ReaderJointCarrier2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.U2752.MaskClasses (inG row2752 htOfKind placeOf)
open _root_.Alias29.U2752.OfferClass (offerWords)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classifyWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (classify_of row_none w0 w1)
open _root_.Alias29.U2754.Images (Bank RawTable)
open _root_.Alias29.Contest (extend)
open _root_.Uniform2752.Reuse.Mask (Addr layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows
  (J_HT3 Replacement Uo₀ endpoint endpoint_fixed fullBlock leaves ownerCarry stop top_fixed)
open _root_.Uniform2752.Reader.PM (Nonces quarter_book packets mask tupleCells)
open _root_.Uniform2752.Reader.QuarterShift
  (deepZeros deepZeros_mask phiShift phiShift_off_quarter phiShift_at_zero zeroMenu realignAfterDeep
    realignAfterDeep_mask realignAfterDeep_off_quarter realignAfterDeep_placed_word
    realignAfterDeep_normalized_quarter)
open _root_.Uniform2752.Reader.ConcreteKernel.UpperNormalization
  (EndpointIndex canonicalEquiv canonical_unclassified endpointAt endpointClass endpointSwap
    endpointSwap_class)
open _root_.Uniform2752.Reader.FocusedOwner (E focus)
open _root_.Uniform2752.Reader.FocusedFoot (focusedFoot focused_replace)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (At at_iff first on_row reads zeroExit)
open _root_.Uniform2752.Reader.PaidCylinder
  (PaidCell paidBase PaidOwnerWords paidOwnerHash paidOwnerWords_of_extension observed_eq_of_paid_words)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt mix movedClass rawRef sameMove unmove)
open _root_.Uniform2752.Reader.PlaceLayers (cls idxL treesL)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (ringQuery ring_low deepQuery deepAt deepAt_some deep_low deep_row shape_disj ring_shape)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
  (actualUpper class_cell isQuarter packed ring_inj word_zero)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (U base key_eq_of_upper_reads labels_eq mask_deep_query operands ordinaryZeros packet)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Alphabet Snapshot cell ringRowAt vectorAt width)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (allowed canonical checkedSome dependency focused focusedQuarter focusedSame lowAt observed publicAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (Scheduled)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (EligiblePaid eligiblePaid_iff_of_schedule offerCarryOf offerCarryOf_congr)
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

/-- Quarter realignment keeps every deep packet word of the input table. -/
theorem realignDeepWord {D : Finset Query} (hb : Bank.book ⊆ D) (S S' : SeedWords)
    (before after : Tables D) (c : DCell) :
    let aligned := realignAfterDeep D (quarter_book hb) S S' before after
    extend D ∅ aligned (deepQuery c) = extend D ∅ after (deepQuery c) := by
  intro aligned
  have inside : deepQuery c ∈ D := hb (Bank.included rfl)
  let q : ↥D := ⟨deepQuery c, inside⟩
  have same : aligned q = after q := calc
    aligned q = mask aligned q := (mask_deep_query aligned c inside).symm
    _ = mask after q := congrFun (realignAfterDeep_mask D (quarter_book hb) S S' before after) q
    _ = after q := mask_deep_query after c inside
  simpa only [q, extend, dif_pos inside] using same

theorem realignDeepLabels {D : Finset Query} (hb : Bank.book ⊆ D) (S S' : SeedWords)
    (before after : Tables D) :
    let aligned := realignAfterDeep D (quarter_book hb) S S' before after
    U S' (extend D ∅ aligned) = U S' (extend D ∅ after) := by
  intro aligned
  apply labels_eq
  intro l _ _
  exact realignDeepWord hb S S' before after (l, operands (U S' (extend D ∅ aligned)) l)

/-- Deep relocation and quarter realignment preserve the words of the same paid owner trace. -/
theorem paidOwnerWords_realign {D : Finset Query} (hb : Bank.book ⊆ D)
    (S S' : SeedWords) (before after : Tables D) (p : P) (G : Hash)
    (agree : ∀ q : D, deepAt (base S (extend D ∅ before)) q.val = none → after q = before q)
    (words : PaidOwnerWords p (ordinaryZeros S (extend D ∅ before) p) (extend D ∅ before) G) :
    let aligned := realignAfterDeep D (quarter_book hb) S S' before after
    PaidOwnerWords p (ordinaryZeros S' (extend D ∅ aligned) p) (extend D ∅ aligned) G := by
  intro aligned
  let H := extend D ∅ before
  let H' := extend D ∅ aligned
  have same (q : D) (offQuarter : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val)
      (offDeep : deepAt (base S H) q.val = none) : H' q.val = H q.val := by
    have eq := (realignAfterDeep_off_quarter D (quarter_book hb) S S' before after q offQuarter).trans
      (agree q offDeep)
    simpa only [H, H', extend, dif_pos q.property] using eq
  constructor
  · intro q pub
    have inside := hb (Bank.included pub.1.1)
    have low := pub.1.2.1
    have offQuarter : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
      rintro ⟨r, _, eq⟩
      rw [← eq] at low
      simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
      omega
    have offDeep : deepAt (base S H) q = none := by
      cases decoded : deepAt (base S H) q with
      | none => rfl
      | some c =>
        have byte := deep_low c
        rw [(deepAt_some (base S H) decoded).2.2] at byte
        omega
    exact (words.publicWord q pub).trans (same ⟨q, inside⟩ offQuarter offDeep).symm
  · intro r pos small
    have inside : ringQuery r ∈ D := hb (Bank.included rfl)
    have offQuarter : ¬ ∃ r', isQuarter r' ∧ ringQuery r' = ringQuery r := by
      rintro ⟨r', yes, eq⟩
      have sameRing := ring_inj eq
      subst r'
      rcases small with row | degree
      · have hit := congrArg Fin.val row
        have quarter := yes.2.1
        omega
      · exact degree.ne yes.2.2
    have offDeep := (shape_disj (base S H) (ring_shape r)).1
    exact (words.low r pos small).trans (same ⟨ringQuery r, inside⟩ offQuarter offDeep).symm
  · intro j
    have zeros : deepZeros D S' aligned p = deepZeros D S' after p :=
      congrFun (deepZeros_mask D S' aligned after (realignAfterDeep_mask D (quarter_book hb) S S' before after)) p
    let q₀ := tupleCells (quarter_book hb) p (deepZeros D S before p) j
    let q₁ := tupleCells (quarter_book hb) p (deepZeros D S' after p) j
    have placed : aligned q₁ = after q₀ := realignAfterDeep_placed_word D (quarter_book hb) S S' before after p j
    have oldQuarter : after q₀ = before q₀ :=
      agree q₀ ((shape_disj (base S H) (ring_shape (packets p (deepZeros D S before p) j))).1)
    rw [← deepZeros_eq_ordinary hb S' aligned p, zeros]
    have old := words.quarter j
    rw [← deepZeros_eq_ordinary hb S before p] at old
    have sameQuarter : H q₀.val = H' q₁.val := by
      simpa only [H, H', extend, dif_pos q₀.property, dif_pos q₁.property] using
        (placed.trans oldQuarter).symm
    exact old.trans sameQuarter

private theorem deep_off_of_low (S : SeedWords) (H : Hash) {q : Query}
    (low : q.2.toNat % 256 ≠ 231) : deepAt (base S H) q = none := by
  cases decoded : deepAt (base S H) q with
  | none => rfl
  | some c => exact (low ((congrArg (· % 256) (deepAt_some (base S H) decoded).2.2).symm.trans
      (deep_low c))).elim

private theorem deep_packet_kind (S : SeedWords) (H : Hash) {q : Query} {c}
    (decoded : deepAt (base S H) q = some c) :
    w0 q % 256 = 231 ∧ q.1 = 0 ∧ classifyWords (w0 q) (w1 q) = .other := by
  obtain ⟨_, single, addr⟩ := deepAt_some (base S H) decoded
  have low := deep_low c
  have row := deep_row c
  rw [addr] at low row
  have tag : w0 q % 256 = 231 := by
    change (unpackWord q.2 0).toNat % 256 = 231
    rw [word_zero, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^64)]
    exact low
  have upper : 2 ≤ w1 q / 2^26 % 64 := by
    change 2 ≤ (unpackWord q.2 1).toNat / 2^26 % 64
    simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have bits : q.2.toNat / 2^64 / 2^26 % 64 = q.2.toNat / 2^90 % 64 := by
      rw [Nat.div_div_eq_div_mul] <;> rfl
    change 2 ≤ (q.2.toNat / 2^64 % 2^64) / 2^26 % 64
    rw [← Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (by decide : 2^26 * 64 ∣ 2^64), Nat.mod_mul_right_div_self, bits]
    exact row
  refine ⟨tag, single, ?_⟩
  unfold classifyWords
  dsimp only
  rw [if_pos tag, if_neg (fun h => Nat.ne_of_gt upper h.2),
    if_neg (fun h => by have := h.2; omega), if_neg (fun h => Nat.not_lt_of_ge upper h.2.2)]

private theorem deep_off_of_row (S : SeedWords) (H : Hash) {q : Query} {v : Addr}
    (row : row2752 q = some v) : deepAt (base S H) q = none := by
  cases decoded : deepAt (base S H) q with
  | none => rfl
  | some c =>
    obtain ⟨tag, single, kind⟩ := deep_packet_kind S H decoded
    have absent := row_none single (by omega : w0 q ≠ 3) (by rw [kind]; rfl)
      (by simp [offerWords, tag]) (by rw [kind]; rfl)
    rw [row] at absent
    cases absent

private theorem deep_off_of_fixed {D : Finset Query} (S : SeedWords) (H : Hash) (q : D)
    (fixed : q ∈ (layoutDeep D).fixed) : deepAt (base S H) q.val = none := by
  cases decoded : deepAt (base S H) q.val with
  | none => rfl
  | some c =>
    obtain ⟨tag, single, kind⟩ := deep_packet_kind S H decoded
    change inG (classifyQuery q.val) at fixed
    rw [classify_of single (by omega : w0 q.val ≠ 3), kind] at fixed
    exact fixed.elim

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

/-- The normalized paid table agrees outside the original deep packet set. -/
theorem normalizedShift_realign (raw : RawTable) (S S' : SeedWords)
    (before after : Tables (domain a Q))
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base S (extend (domain a Q) ∅ before)) q.val = none → after q = before q)
    (q : ↥(domain a Q)) (off : deepAt (base S (extend (domain a Q) ∅ before)) q.val = none) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' before after
    normalizedShift a Q raw S before q = normalizedShift a Q raw S' aligned q := by
  intro aligned
  let D := domain a Q
  let book := quarter_book (bank a Q)
  let B := extend D ∅ before
  let x := shift a Q S before
  let y := shift a Q S' aligned
  let X := extend D ∅ x
  let Y := extend D ∅ y
  have shifted (d : ↥D) (safe : deepAt (base S B) d.val = none) : x d = y d := by
    by_cases quarter : ∃ r, isQuarter r ∧ ringQuery r = d.val
    · have quarterKept (e : ↥D) (h : ∃ r, isQuarter r ∧ ringQuery r = e.val) : after e = before e := by
        obtain ⟨r, _, eq⟩ := h
        apply agree e
        change deepAt (base S B) e.val = none
        rw [← eq]
        exact (shape_disj (base S B) (ring_shape r)).1
      exact (realignAfterDeep_normalized_quarter D book S S' before after quarterKept d quarter).symm
    · change phiShift D book S before d = phiShift D book S' aligned d
      rw [phiShift_off_quarter D book S before d quarter,
        phiShift_off_quarter D book S' aligned d quarter,
        realignAfterDeep_off_quarter D book S S' before after d quarter]
      exact (agree d safe).symm
  have atClass (p : Query) {k : ℕ} (ck : cls p = some k) : X p = Y p := by
    have someClass : (cls p).isSome = true := by simp [ck]
    have tag := ((actualUpper (fun _ => False)).parsed p someClass).2
    have safe : deepAt (base S B) p = none := by
      apply deep_off_of_low S B
      rcases tag with ⟨low, _, _⟩ | ⟨low, _⟩ <;> omega
    by_cases inside : p ∈ D
    · simpa only [X, Y, extend, dif_pos inside] using shifted ⟨p, inside⟩ safe
    · simp only [X, Y, extend, dif_neg inside]
  have mixed : mix (rawRef raw) X = mix (rawRef raw) Y := by
    funext p
    cases ck : cls p with
    | none => simp [mix, ck]
    | some k => simpa [mix, ck] using atClass p ck
  cases ck : cls q.val with
  | none =>
    change canonicalEquiv (bank a Q) raw x q = canonicalEquiv (bank a Q) raw y q
    rw [canonical_unclassified (bank a Q) raw x q ck, canonical_unclassified (bank a Q) raw y q ck]
    exact shifted q off
  | some k =>
    let d := endpointSwap (bank a Q) q
    have atD : cls d.val = some k := (endpointSwap_class (bank a Q) q).trans ck
    have moved : cls (unmove raw X d.val) = some k := by
      rw [sameMove raw X (bank a Q) d.val]
      exact movedClass raw X (bank a Q) d.val k atD
    have same : unmove raw X d.val = unmove raw Y d.val := by
      simp only [unmove, atD, mixed]
    change X (unmove raw X d.val) = Y (unmove raw Y d.val)
    rw [← same]
    exact atClass _ moved

/-- Deep relocation with quarter realignment keeps the focused paid decisions. -/
theorem rowDecisions_realign (input : Input legacy2752.sizes .sign) (raw : RawTable)
    (S S' : SeedWords) (before after : Tables (domain a Q))
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base S (extend (domain a Q) ∅ before)) q.val = none → after q = before q) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' before after
    rowDecisions a Q input raw before S = rowDecisions a Q input raw aligned S' := by
  intro aligned
  let D := domain a Q
  let hb := bank a Q
  let H := extend D ∅ before
  let x := normalizedShift a Q raw S before
  let y := normalizedShift a Q raw S' aligned
  have same (d : ↥D) (held : focusedFoot (posteriorPaidPolicy hb input) E x d) : x d = y d := by
    apply normalizedShift_realign a Q raw S S' before after agree d
    rcases held with extra | chain | top | layer₂ | layer₁ | layer₀ | owner
    · exact extra.elim
    · obtain ⟨l, n, hl, i, j, rfl⟩ := chain
      exact deep_off_of_fixed S H _ (endpoint_fixed hb l n hl i j)
    · obtain ⟨j, rfl, _⟩ := top
      exact deep_off_of_fixed S H _ (top_fixed j)
    · obtain ⟨_, _, _, _, j, rfl, _⟩ := layer₂
      exact deep_off_of_row S H j.property
    · obtain ⟨_, _, _, _, j, rfl, _⟩ := layer₁
      exact deep_off_of_row S H j.property
    · obtain ⟨_, _, _, _, j, rfl, _⟩ := layer₀
      exact deep_off_of_row S H j.property
    · obtain ⟨p, _, j, rfl, _, _⟩ := owner
      exact deep_off_of_row S H j.property
  have replacement : Replacement hb (paidBase hb input) x y :=
    focused_replace (posteriorPaidPolicy hb input) E x y same
  exact replacement.mask_eq

theorem realignHash_eq_of_low (before after : Tables (domain a Q)) (S S' : SeedWords)
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base S (extend (domain a Q) ∅ before)) q.val = none → after q = before q)
    (q : Query) (low : q.2.toNat % 256 ≠ 231) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' before after
    extend (domain a Q) ∅ before q = extend (domain a Q) ∅ aligned q := by
  intro aligned
  let D := domain a Q
  let H := extend D ∅ before
  let G := extend D ∅ aligned
  change H q = G q
  by_cases inside : q ∈ D
  · let d : ↥D := ⟨q, inside⟩
    have offQuarter : ¬ ∃ r, isQuarter r ∧ ringQuery r = d.val := by
      rintro ⟨r, _, eq⟩
      change ringQuery r = q at eq
      rw [← eq] at low
      simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low <;> omega
    have same := (realignAfterDeep_off_quarter D (quarter_book (bank a Q)) S S' before after d
      offQuarter).trans (agree d (deep_off_of_low S H low))
    simpa only [H, G, extend, dif_pos inside] using same.symm
  · simp only [H, G, extend, dif_neg inside]

/-- Realignment preserves all three inputs to the paid posterior. -/
theorem posterior_inputs_realign (input : Input legacy2752.sizes .sign) (raw : RawTable)
    (before after : Tables (domain a Q)) (S S' : SeedWords)
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base S (extend (domain a Q) ∅ before)) q.val = none → after q = before q) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' before after
    rowDecisions a Q input raw before S = rowDecisions a Q input raw aligned S' ∧
      carryOfTop raw before = carryOfTop raw aligned ∧ observedWords a Q before = observedWords a Q aligned := by
  intro aligned
  let H := extend (domain a Q) ∅ before
  let G := extend (domain a Q) ∅ aligned
  have physical := realignHash_eq_of_low a Q before after S S' agree
  have upper := (key_eq_of_upper_reads raw H G (fun q kind => by
    apply physical q
    rcases (class_cell kind).2 with ⟨low, _, _⟩ | ⟨low, _⟩ <;> omega)).1
  exact ⟨rowDecisions_realign a Q input raw S S' before after agree,
    carryOfTop_eq_of_normalized raw upper,
    observedWords_eq a Q (fun q _ low => physical q (by omega))⟩

/-- Equal paid decisions, carry and message words pair the decoded tickets after realignment. -/
def decoded_fiber_realign (input : Input legacy2752.sizes .sign) (raw : RawTable)
    (before after : Tables (domain a Q)) (x y : Payload) (tail : x.2 = y.2)
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base x.1 (extend (domain a Q) ∅ before)) q.val = none → after q = before q) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 y.1 before after
    {j : Fin (decoded a Q input).N // (decoded a Q input).dec raw before j = x} ≃
      {j : Fin (decoded a Q input).N // (decoded a Q input).dec raw aligned j = y} := by
  intro aligned
  obtain ⟨decisions, carry, words⟩ := posterior_inputs_realign a Q input raw before after x.1 y.1 agree
  exact decoded_fiber_congr_payload a Q input raw tail decisions carry words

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
  have mem := bank a Q (Bank.included one)
  let d : ↥(domain a Q) := ⟨q, mem⟩
  have same : shift a Q s h d = h d :=
    phiShift_off_quarter (domain a Q) (quarter_book (bank a Q)) s h d off
  have word := normalizedShift_splice_on_row a Q raw h s dummy d row
  simpa [extend, mem, d] using word.trans same

theorem normalizedSpliced_public_word (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (dummy : ↥msgCoordinates → BitVec 256) {p : P}
    (q : Query) (public : publicAt p q) :
    extend (domain a Q) ∅ (spliceMsg (normalizedShift a Q raw s h) dummy) q =
      extend (domain a Q) ∅ h q :=
  normalizedSpliced_nonquarter_word a Q raw h s dummy q public.1.1 public.2
    (public_off_quarter public)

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

/-- The ordered observation uses the same paid words, start and upper-exit test on both tables. -/
theorem orderedState_realign (input : Input legacy2752.sizes .sign) (raw : RawTable)
    (S S' : SeedWords) (before after : Tables (domain a Q))
    (agree : ∀ q : ↥(domain a Q),
      deepAt (base S (extend (domain a Q) ∅ before)) q.val = none → after q = before q)
    (p : P) :
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' before after
    let H := extend (domain a Q) ∅ before
    let H' := extend (domain a Q) ∅ aligned
    (observed p (ordinaryZeros S H p) H (jointOwnerStartAt input p (offerCarryOf raw H p))
        (∃ x : Paid, x.p = p ∧ EligiblePaid raw H x) =
      observed p (ordinaryZeros S' H' p) H' (jointOwnerStartAt input p (offerCarryOf raw H' p))
        (∃ x : Paid, x.p = p ∧ EligiblePaid raw H' x)) ∧
      vectorAt p (ordinaryZeros S H p) H = vectorAt p (ordinaryZeros S' H' p) H' := by
  intro aligned H H'
  let Y := spliceMsg (normalizedShift a Q raw S before) (fun _ => 0)
  have old : PaidOwnerWords p (ordinaryZeros S H p) H (paidOwnerHash p Y) :=
    paidOwnerWords_of_extension Y
      (normalizedSpliced_public_word a Q raw before S _)
      (normalizedSpliced_low_word a Q raw before S _)
      (normalizedSpliced_quarter_word a Q raw before S _ p)
  have new : PaidOwnerWords p (ordinaryZeros S' H' p) H' (paidOwnerHash p Y) :=
    paidOwnerWords_realign (bank a Q) S S' before after p _ agree old
  have physical := realignHash_eq_of_low a Q before after S S' agree
  have direct (q : Query) (h : Direct q) : H' q = H q := by
    apply (physical q ?_).symm
    rcases h.2.1 with low | low <;> omega
  have schedule : Scheduled raw H H' := by
    intro q _ k atClass
    have someClass : (cls q).isSome = true := by simp [atClass]
    have tag := ((actualUpper (fun _ => False)).parsed q someClass).2
    apply (physical q ?_).symm
    rcases tag with ⟨low, _, _⟩ | ⟨low, _⟩ <;> omega
  have higher : (∃ x : Paid, x.p = p ∧ EligiblePaid raw H x) ↔
      (∃ x : Paid, x.p = p ∧ EligiblePaid raw H' x) :=
    exists_congr fun x => and_congr_right fun _ => eligiblePaid_iff_of_schedule schedule direct x
  refine ⟨?_, old.vector.symm.trans new.vector⟩
  rw [← offerCarryOf_congr schedule direct p, ← propext higher]
  exact observed_eq_of_paid_words _ _ old new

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
    have mem := bank a Q (Bank.included one)
    let d : ↥(domain a Q) := ⟨u, mem⟩
    simpa [extend, mem, d] using paid_owner_at Y p d row kept
  change focused p (ordinaryZeros s H p) H q = G q
  rcases allowed_shape L x on with public | low | ⟨j, rfl⟩
  · rw [focusedSame _ _ (.inl public), atWord q public.1.1 public.2 (.inl (public_off_quarter public))]
    exact (normalizedSpliced_public_word a Q raw h s dummy q public).symm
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
#print axioms realignDeepWord
#print axioms realignDeepLabels
#print axioms paidOwnerWords_realign
#print axioms normalizedShift_realign
#print axioms rowDecisions_realign
#print axioms realignHash_eq_of_low
#print axioms posterior_inputs_realign
#print axioms decoded_fiber_realign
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
#print axioms orderedState_realign
#print axioms normalizedShift_focused_owner_reads
#print axioms normalizedShift_paid_owner_succeeds
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
