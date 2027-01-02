import Uniform2752NonceFreshSplit
import Uniform2752NoncePoolScope
import Uniform2752NoncePaidBase
import Uniform2752NonceDirectGate
import ReaderUpperEndpoints2752
import Uniform2752ReaderPhysicalSchedule
import ReaderFocusedFoot2752
import Uniform2752ReaderPanels
import Uniform2752NonceCleanPair

/-! See `docs/reduction/NonceSlotMarginal2752.md`. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752 Top)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.MaskClasses
  (hG inG row2752 kindRow htOfKind offerAddr2752 placeOf posAddr)
open _root_.Alias29.U2752.OfferClass (offerOf offerWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0 w1)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Images.FieldTree (Node chainNodeOf)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShiftEquiv phiShift_off_quarter realignAfterDeep realignAfterDeep_off_quarter)
open _root_.Uniform2752.Reader.ConcreteKernel.UpperNormalization
  (EndpointIndex endpointAt endpointClass endpointClass_lt canonicalEquiv canonical_at_endpoint
   canonical_msgWords canonical_inverse_splice canonical_unclassified)
open _root_.Uniform2752.Reader.PlaceLayers (allSched allSched_cls allSched_n allTrees cls clsK total treesL)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt fedMixed mix rawRef step)
open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidBase)
open _root_.Uniform2752.Reuse.Mask (Addr)
open _root_.Uniform2752.Reuse.Mask.LogRows (J_HT3 Tri decisions fullBlock leaves project tau topPacket)
open _root_.Uniform2752.GiveUp.LogRows (addr addr_rank)
open _root_.Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
  (actualUpper chainKind class_cell isQuarter parsedK treeKind upperTag)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow (clean_normalized)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed keptScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
open _root_.Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open _root_.Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Uniform2752.Reader.Program (queryList)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords SaltWords)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.FitsCert (Branch Tail)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000

abbrev Payload := SeedWords × SaltWords × SecretKey × (↥msgCoordinates → BitVec 256) × Option FibTab

variable {D : Finset Query}

private def carryPair (pair : Node × Node) : Carry point2752 :=
  fun s _ _ _ _ => ⟨Top.markFor pair s.2.2.2.val, Top.token_lt _⟩

private def carryAt (raw : RawTable) (table : Tables D) : Carry point2752 :=
  carryPair ((normalized raw (extend D ∅ table)).getD (0,0))

/-- The token of the normalized top pair on the cleaned table, at the given HT3 place. -/
def carryOfTop (raw : RawTable) (h : Tables D) : Carry point2752 := carryAt raw (cleanTab h)

theorem carryOfTop_eq_of_normalized (raw : RawTable) {h g : Tables D}
    (same : normalized raw (extend D ∅ h) = normalized raw (extend D ∅ g)) :
    carryOfTop raw h = carryOfTop raw g := by
  unfold carryOfTop carryAt
  rw [clean_normalized raw h, clean_normalized raw g, same]

theorem carry_on_queries (raw : RawTable) (h g : Tables D) :
    let H := extend D ∅ (cleanTab h)
    let G := extend D ∅ (cleanTab g)
    (∀ q ∈ queryList (mixed raw H) (layerLeaves 0 3 0), mixed raw H q = mixed raw G q) →
    (∀ q, keptScan raw H q → H q = G q) →
    carryOfTop raw h = carryOfTop raw g := by
  intro H G leaves keep
  exact congrArg (fun pair => carryPair (pair.getD (0,0))) (extra_scan_fixed leaves keep).1

theorem carry_splice (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    carryOfTop raw (spliceMsg h dummy) = carryOfTop raw h :=
  congrArg (carryAt raw) (cleanTab_spliceMsg h dummy)

variable (a : Adversary SignerLog.sub.sizes) (Q : Nat)
    (input : Input legacy2752.sizes .sign)

/-- The same shift is used by the paid-row freshness test and the posterior decoder. -/
def shift (s : SeedWords) : Equiv.Perm (Tables (domain a Q)) :=
  phiShiftEquiv (domain a Q) (quarter_book (bank a Q)) s

theorem carry_shift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    carryOfTop raw (shift a Q s h) = carryOfTop raw h :=
  congrArg (carryAt raw) (cleanTab_phiShift (quarter_book (bank a Q)) s h)

/-- Canonical paid coordinates of the physical quarter-shifted table. -/
def normalizedShift (raw : RawTable) (s : SeedWords) : Equiv.Perm (Tables (domain a Q)) :=
  (shift a Q s).trans (canonicalEquiv (bank a Q) raw)

def physicalTarget (raw : RawTable) (h : Tables (domain a Q)) : Tables (domain a Q) :=
  (canonicalEquiv (bank a Q) raw).symm h

theorem physicalTarget_shift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    physicalTarget a Q raw (normalizedShift a Q raw s h) = shift a Q s h :=
  (canonicalEquiv (bank a Q) raw).symm_apply_apply (shift a Q s h)

theorem physicalTarget_splice (raw : RawTable) (h : Tables (domain a Q))
    (dummy : ↥msgCoordinates → BitVec 256) :
    physicalTarget a Q raw (spliceMsg h dummy) = spliceMsg (physicalTarget a Q raw h) dummy :=
  canonical_inverse_splice (bank a Q) raw h dummy

def normalizedCarry (raw : RawTable) (h : Tables (domain a Q)) : Carry point2752 :=
  carryOfTop raw (physicalTarget a Q raw h)

theorem normalizedCarry_shift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    normalizedCarry a Q raw (normalizedShift a Q raw s h) = carryOfTop raw h := by
  unfold normalizedCarry
  rw [physicalTarget_shift, carry_shift]

theorem normalizedCarry_splice (raw : RawTable) (h : Tables (domain a Q))
    (dummy : ↥msgCoordinates → BitVec 256) :
    normalizedCarry a Q raw (spliceMsg h dummy) = normalizedCarry a Q raw h := by
  unfold normalizedCarry
  rw [physicalTarget_splice, carry_splice]

private theorem low_off_quarter {q : Query} (low : q.2.toNat % 256 ≠ 231) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  rintro ⟨r, _, eq⟩
  have ringLow : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
    exact ring_low r
  exact low (eq ▸ ringLow)

private theorem tagged_off_quarter {q : Query} (tagged : upperTag q.2.toNat) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  apply low_off_quarter
  rcases tagged with ⟨low, _, _⟩ | ⟨low, _⟩ <;> omega

private theorem classified_off_quarter {q : Query} {k : ℕ} (classAt : cls q = some k) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
  have someClass : (cls q).isSome = true := by simp [classAt]
  exact tagged_off_quarter ((actualUpper (fun _ => False)).parsed q someClass).2

private theorem direct_of_tree {q : Query} (kind : treeKind (classifyQuery q))
    (off : cls q = none) : Direct q := by
  obtain ⟨single, tag⟩ := class_cell (.inr kind)
  rcases tag with ⟨low, _, _⟩ | ⟨low, _⟩
  · exact ⟨single, .inr low, off⟩
  · exact ⟨single, .inl low, off⟩

theorem top_block_direct (q : J_HT3 (domain a Q)) : Direct q.val.val := by
  have top : topPacket (classifyQuery q.val.val) := q.property
  have kind : clsK (classifyQuery q.val.val) = none ∧ treeKind (classifyQuery q.val.val) := by
    generalize classifyQuery q.val.val = k at top ⊢
    cases k <;> simp_all [topPacket, clsK, treeKind]
  exact direct_of_tree kind.2 kind.1

private theorem posAddr_rank_zero (n : ℕ) {v : Addr} (eq : posAddr n = some v) :
    v.rank = 0 := by
  unfold posAddr at eq
  split at eq
  · cases eq
    rfl
  · contradiction

private theorem direct_of_offer {q : Query} {o : _root_.Alias29.U2752.OfferClass.Offer}
    (issued : offerOf q = some o) : Direct q := by
  unfold offerOf at issued
  split at issued
  · contradiction
  split at issued
  · contradiction
  rename_i single
  change offerWords (w0 q) (w1 q) = some o at issued
  unfold offerWords at issued
  split at issued
  · rename_i fields
    exact Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate.offer (not_not.mp single) fields.1
  · contradiction

theorem row_unclassified {q : Query} {v : Addr} (row : row2752 q = some v) :
    cls q = none := by
  cases ck : cls q with
  | none => rfl
  | some k =>
    have classified : (clsK (classifyQuery q)).isSome = true := by
      change (cls q).isSome = true
      rw [ck]
      rfl
    have chain := parsedK (classifyQuery q) classified
    have fixed : q ∈ _root_.Alias29.U2752.MaskClasses.G2752 := by
      change inG (classifyQuery q)
      cases kind : classifyQuery q <;> simp_all [chainKind, inG]
    have absent := hG q fixed
    rw [row] at absent
    contradiction

theorem upper_row_direct {q : Query} {v : Addr} (positive : 0 < v.rank)
    (row : row2752 q = some v) : Direct q := by
  have off := row_unclassified row
  unfold row2752 kindRow at row
  cases tree : htOfKind (classifyQuery q) with
  | some u =>
    have kind : treeKind (classifyQuery q) := by
      cases kind : classifyQuery q <;> simp_all [htOfKind, treeKind]
    exact direct_of_tree kind off
  | none =>
    rw [tree] at row
    change (offerAddr2752 q).orElse (fun _ => (placeOf (classifyQuery q) q).bind posAddr) =
      some v at row
    cases offer : offerOf q with
    | some o => exact direct_of_offer offer
    | none =>
      have leaf : (placeOf (classifyQuery q) q).bind posAddr = some v := by
        simpa [offerAddr2752, offer] using row
      cases place : placeOf (classifyQuery q) q with
      | none => simp [place] at leaf
      | some n =>
        have zero := posAddr_rank_zero n (by simpa [place] using leaf)
        omega

theorem paid_block_direct {D : Finset Query} {p : _root_.Uniform2752.Digest.Place}
    {l : Layer} (j : PaidCell D p l) : Direct j.val.val := by
  apply upper_row_direct (v := addr (index (layerNumber l)).val p) _ j.property
  rw [addr_rank]
  · exact Nat.succ_pos _
  · exact Nat.le_of_lt_succ (index (layerNumber l)).isLt

theorem normalizedShift_direct (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (q : ↥(domain a Q)) (direct : Direct q.val) :
    normalizedShift a Q raw s h q = h q := by
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val := by
    apply low_off_quarter
    rcases direct.2.1 with lo | lo <;> omega
  change canonicalEquiv (bank a Q) raw (shift a Q s h) q = h q
  rw [canonical_unclassified (bank a Q) raw (shift a Q s h) q direct.2.2]
  exact phiShift_off_quarter (domain a Q) (quarter_book (bank a Q)) s h q off

/-- The normalization keeps each address in the HT3 traversal block at its original value. -/
theorem normalizedShift_top_block (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (q : J_HT3 (domain a Q)) :
    normalizedShift a Q raw s h q.val = h q.val :=
  normalizedShift_direct a Q raw h s q.val (top_block_direct a Q q)

theorem normalizedShift_direct_read (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (actual : Hash)
    (agree : ∀ q, Direct q → actual q = extend (domain a Q) ∅ h q)
    (q : ↥(domain a Q)) (direct : Direct q.val) :
    normalizedShift a Q raw s h q = actual q.val := by
  rw [normalizedShift_direct a Q raw h s q direct, agree _ direct]
  simp [extend, q.property]

theorem normalizedShift_paid_block (raw : RawTable) (h : Tables (domain a Q))
    (s : SeedWords) (actual : Hash)
    (agree : ∀ q, Direct q → actual q = extend (domain a Q) ∅ h q)
    (p : _root_.Uniform2752.Digest.Place) (l : Layer) :
    fullBlock (fun j : PaidCell (domain a Q) p l => normalizedShift a Q raw s h j.val)
      actual :=
  fun j => normalizedShift_direct_read a Q raw h s actual agree j.val (paid_block_direct j)

private theorem shift_on_class (h : Tables (domain a Q)) (s : SeedWords)
    {q : Query} {k : ℕ} (classAt : cls q = some k) (inside : q ∈ domain a Q) :
    shift a Q s h ⟨q, inside⟩ = h ⟨q, inside⟩ :=
  phiShift_off_quarter (domain a Q) (quarter_book (bank a Q)) s h
    ⟨q, inside⟩ (classified_off_quarter classAt)

theorem feedAt_shift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (k : ℕ) (hk : k < total) :
    feedAt raw (extend (domain a Q) ∅ (shift a Q s h)) k =
      feedAt raw (extend (domain a Q) ∅ h) k := by
  let H := extend (domain a Q) ∅ h
  let G := extend (domain a Q) ∅ (shift a Q s h)
  have mixed : mix (rawRef raw) G = mix (rawRef raw) H := by
    funext q
    cases classAt : cls q with
    | none => simp [mix, classAt]
    | some i =>
      have inside := bank a Q (Uniform2752.Reader.PM.UpperWalk.bank (step classAt))
      simpa [mix, classAt, H, G, extend, inside] using shift_on_class a Q h s classAt inside
  change G ((allSched 0).tp k (mix (rawRef raw) G)) = H ((allSched 0).tp k (mix (rawRef raw) H))
  rw [mixed]
  let q := (allSched 0).tp k (mix (rawRef raw) H)
  have bounded : k < (allSched 0).n := by simpa only [allSched_n] using hk
  have classAt : cls q = some k :=
    (congrFun (allSched_cls 0).symm _).trans ((allSched 0).htp k bounded (mix (rawRef raw) H))
  have inside := bank a Q (Uniform2752.Reader.PM.UpperWalk.bank (step classAt))
  change G q = H q
  simpa [G, H, extend, inside] using shift_on_class a Q h s classAt inside

theorem normalizedShift_endpoint (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (e : EndpointIndex) :
    normalizedShift a Q raw s h (endpointAt (bank a Q) e) =
      feedAt raw (extend (domain a Q) ∅ h) (endpointClass e) :=
  (canonical_at_endpoint (bank a Q) raw (shift a Q s h) e).trans
    (feedAt_shift a Q raw h s (endpointClass e) (endpointClass_lt e))

def physicalTau (raw : RawTable) (h : Tables (domain a Q))
    (l : Fin 4) (n : Fin (treesL l.val)) : Tri l.val :=
  fun i j => project (feedAt raw (extend (domain a Q) ∅ h) (endpointClass ⟨l, n, i, j⟩))

theorem normalizedShift_tau (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (l : Fin 4) (n : Fin (treesL l.val)) :
    tau (bank a Q) l.val n.val (normalizedShift a Q raw s h) = physicalTau a Q raw h l n := by
  funext i j
  exact congrArg project (normalizedShift_endpoint a Q raw h s ⟨l, n, i, j⟩)

theorem project_chainNodeOf (answer : BitVec 256) :
    (project answer).val = (chainNodeOf answer).toNat := by
  have lo : (answer.extractLsb' 0 121).toNat = answer.toNat % 2 ^ 121 := by
    simp [BitVec.extractLsb'_toNat]
  have hi : (answer.extractLsb' 128 64).toNat = answer.toNat / 2 ^ 128 % 2 ^ 64 := by
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have projection :
      (answer.extractLsb' 0 121).toNat + (answer.extractLsb' 128 64).toNat % 131 * 2 ^ 121 =
        (project answer).val := by
    rw [lo, hi]
    change _ = answer.toNat % 2 ^ 121 + 2 ^ 121 * (answer.toNat / 2 ^ 128 % 2 ^ 64 % 131)
    rw [Nat.mul_comm (answer.toNat / 2 ^ 128 % 2 ^ 64 % 131) (2 ^ 121)]
  have fits :
      (answer.extractLsb' 0 121).toNat + (answer.extractLsb' 128 64).toNat % 131 * 2 ^ 121 <
        2 ^ 129 := by
    rw [projection]
    exact lt_trans (project answer).isLt (by decide +kernel)
  simpa only [chainNodeOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using projection.symm

theorem normalizedShift_tau_node (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (l : Fin 4) (n : Fin (treesL l.val)) (i : Fin (leaves l.val)) (j : Fin 3) :
    (tau (bank a Q) l.val n.val (normalizedShift a Q raw s h) i j).val =
      (chainNodeOf (feedAt raw (extend (domain a Q) ∅ h) (endpointClass ⟨l, n, i, j⟩))).toNat := by
  rw [normalizedShift_tau]
  exact project_chainNodeOf _

/-- Identify a projected endpoint with the reply read at its scheduled chain query. -/
theorem normalizedShift_tau_node_of_reply
    (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords)
    (l : Fin 4) (n : Fin (treesL l.val)) (i : Fin (leaves l.val)) (j : Fin 3)
    (actual : Hash) (q : Query)
    (onWalk : q ∈ queryList (mixed raw (extend (domain a Q) ∅ h)) (allTrees 0))
    (atClass : cls q = some (endpointClass ⟨l, n, i, j⟩))
    (reply : actual q = extend (domain a Q) ∅ h q) :
    (tau (bank a Q) l.val n.val (normalizedShift a Q raw s h) i j).val =
      (chainNodeOf (actual q)).toNat := by
  have feed := fedMixed raw (extend (domain a Q) ∅ h) q onWalk _ atClass
  have same : extend (domain a Q) ∅ h q =
      feedAt raw (extend (domain a Q) ∅ h) (endpointClass ⟨l, n, i, j⟩) := by
    simpa only [mix, atClass] using feed
  rw [normalizedShift_tau_node, ← same, ← reply]

theorem paid_suffix_index_lt (s : Tail) : s.1.val + 512 * s.2.val < treesL 1 := by
  have leaf := s.1.isLt
  have top := s.2.isLt
  norm_num [treesL] <;> omega

theorem paid_branch_index_lt (b : Branch) :
    b.1.val + 1024 * (b.2.1.val + 512 * b.2.2.val) < treesL 0 := by
  have branch := b.1.isLt
  have suffix := paid_suffix_index_lt b.2
  norm_num [treesL] at suffix ⊢
  omega

def rowDecisions (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :=
  decisions (bank a Q) (paidBase (bank a Q) input) (normalizedShift a Q raw s h)

def rowDecoder (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :=
  decoderP point2752 (quietScan (carryOfTop raw h)) (rowDecisions a Q input raw h s)

def observedWords (h : Tables (domain a Q)) (rm : Salt × Message) : BitVec 256 :=
  h ⟨msg rm.1 rm.2, messages a Q rm.1 rm.2⟩

theorem observedWords_normalizedShift (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    observedWords a Q (normalizedShift a Q raw s h) = observedWords a Q h :=
  (canonical_msgWords (bank a Q) raw (shift a Q s h) (fun rm => messages a Q rm.1 rm.2)).trans
    (msgWords_phiShift (fun rm => messages a Q rm.1 rm.2) (quarter_book (bank a Q)) s h)

theorem observedWords_eq {h g : Tables (domain a Q)}
    (agree : ∀ q ∈ domain a Q, q.2.toNat % 256 = 3 →
      extend (domain a Q) ∅ h q = extend (domain a Q) ∅ g q) :
    observedWords a Q h = observedWords a Q g := by
  funext rm
  have mem := messages a Q rm.1 rm.2
  have same := agree (msg rm.1 rm.2) mem (msg_low rm.2 rm.1)
  simpa only [observedWords, extend, dif_pos mem] using same

theorem observedWords_realignAfterDeep (old new : SeedWords) (before after : Tables (domain a Q)) :
    observedWords a Q (realignAfterDeep (domain a Q) (quarter_book (bank a Q)) old new before after) =
      observedWords a Q after := by
  apply observedWords_eq
  intro q inside low
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
    rintro ⟨r, _, eq⟩
    rw [← eq] at low
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
    omega
  have same := realignAfterDeep_off_quarter (domain a Q) (quarter_book (bank a Q)) old new before after
    ⟨q, inside⟩ off
  simpa only [extend, dif_pos inside] using same

/-- The posterior for the paid base, normalized top carry, and observed message replies. -/
def kernel : RawTable → Tables (domain a Q) → Payload → ℚ :=
  posteriorKernel
    (fun raw h s => decide (usable (rowDecisions a Q input raw h s)))
    (rowDecoder a Q input) (fun _ h => observedWords a Q h)

/-- The posterior weight can be compared across a change of seed as well as a change of table. -/
theorem kernel_congr_payload (raw : RawTable) {h g : Tables (domain a Q)} {x y : Payload}
    (tail : x.2 = y.2) (decisionsEq : rowDecisions a Q input raw h x.1 = rowDecisions a Q input raw g y.1)
    (carryEq : carryOfTop raw h = carryOfTop raw g) (wordsEq : observedWords a Q h = observedWords a Q g) :
    kernel a Q input raw h x = kernel a Q input raw g y := by
  simp only [kernel, posteriorKernel, posteriorProductWt, rowDecoder,
    decisionsEq, carryEq, wordsEq, tail]

theorem kernel_congr (raw : RawTable) {h g : Tables (domain a Q)} (x : Payload)
    (decisionsEq : rowDecisions a Q input raw h x.1 = rowDecisions a Q input raw g x.1)
    (carryEq : carryOfTop raw h = carryOfTop raw g) (wordsEq : observedWords a Q h = observedWords a Q g) :
    kernel a Q input raw h x = kernel a Q input raw g x :=
  kernel_congr_payload a Q input raw rfl decisionsEq carryEq wordsEq

def decoded : DecodedKernel (kernel a Q input) := by
  unfold kernel
  exact posteriorDecodedKernel _ _ _

/-- Pair the actual installed decoder tickets once the observed posterior inputs agree. -/
def decoded_fiber_congr_payload (raw : RawTable) {h g : Tables (domain a Q)} {x y : Payload}
    (tail : x.2 = y.2) (decisionsEq : rowDecisions a Q input raw h x.1 = rowDecisions a Q input raw g y.1)
    (carryEq : carryOfTop raw h = carryOfTop raw g) (wordsEq : observedWords a Q h = observedWords a Q g) :
    {j : Fin (decoded a Q input).N // (decoded a Q input).dec raw h j = x} ≃
      {j : Fin (decoded a Q input).N // (decoded a Q input).dec raw g j = y} :=
  (decoded a Q input).fiberEquivOfWeight raw h g x y
    (kernel_congr_payload a Q input raw tail decisionsEq carryEq wordsEq).symm

theorem flat : Marginal.Flat (kernel a Q input) := by
  unfold kernel
  exact posteriorKernel_flat _ _ _

/-- The marginal consumed by `certificate_same` for this decoder and seed projection. -/
theorem seed_count (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    (Fintype.card {i : Fin (decoded a Q input).N //
      ((decoded a Q input).dec raw h i).1 = s} : ℚ) =
    ((decoded a Q input).N : ℚ) / Fintype.card SeedWords :=
  Marginal.seed_fibre_mass (decoded a Q input) (flat a Q input) raw h s

#print axioms carryOfTop
#print axioms carryOfTop_eq_of_normalized
#print axioms carry_on_queries
#print axioms carry_shift
#print axioms carry_splice
#print axioms physicalTarget_shift
#print axioms physicalTarget_splice
#print axioms normalizedCarry_shift
#print axioms normalizedCarry_splice
#print axioms normalizedShift_top_block
#print axioms top_block_direct
#print axioms row_unclassified
#print axioms upper_row_direct
#print axioms paid_block_direct
#print axioms normalizedShift_direct
#print axioms normalizedShift_direct_read
#print axioms normalizedShift_paid_block
#print axioms feedAt_shift
#print axioms normalizedShift_endpoint
#print axioms normalizedShift_tau
#print axioms project_chainNodeOf
#print axioms normalizedShift_tau_node
#print axioms normalizedShift_tau_node_of_reply
#print axioms paid_suffix_index_lt
#print axioms paid_branch_index_lt
#print axioms observedWords_normalizedShift
#print axioms observedWords_eq
#print axioms kernel_congr
#print axioms observedWords_realignAfterDeep
#print axioms kernel_congr_payload
#print axioms decoded
#print axioms decoded_fiber_congr_payload
#print axioms flat
#print axioms seed_count
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
