import ReaderSeededPaidCoordinates2752
import ReaderQuarterSpliceInverse2752
import ReaderReceiptBytesAssembly2752

/-! Equal seeded tags give agreement on the reached receipt inputs. See ReaderJointCarrier2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (request)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (installationSeed)
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open _root_.Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.PM.UpperWalk (mix rawRef)
open _root_.Uniform2752.Reader.PlaceLayers (cls)
open _root_.Uniform2752.Reader.QuarterShift (phiShift)
open Uniform2754.Calls.Wire (Ring)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (DCell Tp deepQuery ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (actualUpper class_cell)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Menu U labels_eq ordinaryZeros operands trialSites)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier (Var)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (Scheduled keptScan mixed normalized scan scanTags treeList)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (EligiblePaid eligiblePaid_iff_of_schedule offerCarryOf offerCarryOf_congr)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (DirectData IssuedEvidence OwnerInputs ReceiptAgreement SharedKeyBytes directRows
   issuedEvidence_of_sharedTests jointOwnerStartAt offerCarry offerInputs orderedTable ordinaryVector
   sharedData sharedKeyBytes_of_receiptAgreement)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (vectorAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (focused observed)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Half)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)

theorem seededPaidTag_same_words (t u : SeededMember a Q input)
    (same : seededPaidTag a Q input b₀ t = seededPaidTag a Q input b₀ u) :
    letI := seededMemberTab a Q input
    t.val.2.1.1 = u.val.2.1.1 ∧
      (rowValue a Q input (movedRow a Q input t)).1 =
        (rowValue a Q input (movedRow a Q input u)).1 ∧
      ∀ q, q ∉ msgCoordinates →
        extend (domain a Q) ∅ (MemberTab.tab u) q = extend (domain a Q) ∅ (MemberTab.tab t) q := by
  letI := seededMemberTab a Q input
  let t₀ := movedRow a Q input t
  let u₀ := movedRow a Q input u
  let bt := seededPaidTag a Q input b₀ t
  let bu := seededPaidTag a Q input b₀ u
  have pickT := seededPaidTag_selected a Q input b₀ t
  have pickU := seededPaidTag_selected a Q input b₀ u
  obtain ⟨rawT, seedT, _⟩ := movedRow_selected_coordinates a Q input t bt pickT
  obtain ⟨rawU, seedU, _⟩ := movedRow_selected_coordinates a Q input u bu pickU
  have tagEq := congrArg (tagData a Q input) same
  have raw := rawT.symm.trans ((congrArg TagData.raw tagEq).trans rawU)
  have seed := seedT.symm.trans ((congrArg TagData.seed tagEq).trans seedU)
  have hideT := seeded_record_spliced a Q input t₀ bt pickT
  have hideU := seeded_record_spliced a Q input u₀ bu pickU
  have sameSpliced := hideT.symm.trans
    ((congrArg (fun b => (seededRecord a Q input b).spliced) same).trans hideU)
  rw [← seed] at sameSpliced
  let book := quarter_book (bank a Q)
  let S := (rowValue a Q input t₀).1
  have recovered := congrArg (phiShift (domain a Q) book S) sameSpliced
  change phiShift (domain a Q) book S
      (spliceMsg (phiShift (domain a Q) book S t₀.2.2.1) (rowValue a Q input t₀).2.2.2.1) =
    phiShift (domain a Q) book S
      (spliceMsg (phiShift (domain a Q) book S u₀.2.2.1) (rowValue a Q input u₀).2.2.2.1)
    at recovered
  simp only [phiShift_spliced_inverse] at recovered
  refine ⟨raw, seed, ?_⟩
  intro q off
  by_cases mem : q ∈ domain a Q
  · have word := congrFun recovered (⟨q, mem⟩ : ↥(domain a Q))
    change extend (domain a Q) ∅ u₀.2.2.1 q = extend (domain a Q) ∅ t₀.2.2.1 q
    simpa only [extend, dif_pos mem, spliceMsg, dif_neg off, Option.getD_none] using word.symm
  · simp [extend, mem]

private theorem ring_not_message (r : Ring) : ringQuery r ∉ msgCoordinates := by
  intro mem
  have low := messageCoordinate_low mem
  simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
  contradiction

private theorem direct_not_message {q : Query} (direct : Direct q) : q ∉ msgCoordinates := by
  intro mem
  have low := messageCoordinate_low mem
  rcases direct.2.1 with byte | byte <;> omega

private theorem chain_not_message {q : Query} {i : ℕ} (classified : cls q = some i) :
    q ∉ msgCoordinates := by
  intro mem
  have low := messageCoordinate_low mem
  have someClass : (cls q).isSome = true := by rw [classified]; rfl
  rcases ((actualUpper (fun _ => False)).parsed q someClass).2 with
    ⟨byte, _, _⟩ | ⟨byte, _⟩ <;> omega

private theorem topTree_not_message {raw : _root_.Alias29.U2754.Images.RawTable}
    {h : Hash} {q : Query} (held : keptScan raw h q) :
    q ∉ msgCoordinates := by
  intro member
  have low := messageCoordinate_low member
  have kind := treeList _ _ (_root_.Alias29.U2752.Top.scan_queries scanTags _) q held
  have tagged := (Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.class_cell (.inr kind.1)).2
  rcases tagged with ⟨byte, _, _⟩ | ⟨byte, _⟩ <;> omega

variable
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Var)

theorem seededReceiptAgreement (t u : SeededMember a Q input)
    (same : seededPaidTag a Q input b₀ t = seededPaidTag a Q input b₀ u) :
    letI := seededMemberTab a Q input
    ReceiptAgreement input (seededPinnedData a Q input desks b₀ d menu) f (bank a Q) Q t u := by
  letI := seededMemberTab a Q input
  let H := extend (domain a Q) ∅ (MemberTab.tab t)
  let G := extend (domain a Q) ∅ (MemberTab.tab u)
  let S := (rowValue a Q input (movedRow a Q input t)).1
  let R := t.val.2.1.1
  obtain ⟨raw, seed, words⟩ := seededPaidTag_same_words a Q input b₀ t u same
  have dir : ∀ q, Direct q → G q = H q := fun q h => words q (direct_not_message h)
  have chain : ∀ q i, cls q = some i → G q = H q :=
    fun q _ h => words q (chain_not_message h)
  have deep : U S H = U S G := by
    apply labels_eq
    intro l _ _
    exact (words _ (deepQuery_off_message (l, operands (U S H) l))).symm
  have zeros (p : P) : ordinaryZeros S H p = ordinaryZeros S G p := by
    unfold ordinaryZeros
    rw [deep]
  have ring (r : Ring) : G (ringQuery r) = H (ringQuery r) := words _ (ring_not_message r)
  have vectors (p : P) : vectorAt p (ordinaryZeros S H p) H =
      vectorAt p (ordinaryZeros S G p) G := by
    rw [zeros]
    have lp : (fun r : Ring => H (ringQuery r)) = (fun r : Ring => G (ringQuery r)) :=
      funext fun r => (ring r).symm
    have qp : (fun j => H (ringQuery (_root_.Uniform2752.Reader.PM.packets p (ordinaryZeros S G p) j))) =
        (fun j => G (ringQuery (_root_.Uniform2752.Reader.PM.packets p (ordinaryZeros S G p) j))) :=
      funext fun j => (ring _).symm
    unfold vectorAt
    rw [lp, qp]
  have focus (p : P) : focused p (ordinaryZeros S H p) H =
      focused p (ordinaryZeros S G p) G := by
    rw [zeros]
    funext q
    unfold focused
    split
    · exact (ring _).symm
    · split
      · rename_i good
        rcases good with pub | ⟨r, _, _, rfl⟩
        · exact (dir q pub.1).symm
        · exact (ring r).symm
      · rfl
  have scheduled : Scheduled R H G := fun q _ i h => chain q i h
  have mixedEq : mixed R H = mixed R G := by
    funext q
    cases ck : cls q with
    | none => simp only [mixed, mix, ck, Option.isSome_none, Bool.false_eq_true, if_false]
    | some i =>
      simpa only [mixed, mix, ck, Option.isSome_some, if_true] using (chain q i ck).symm
  have pair : normalized R H = normalized R G :=
    (extra_scan_fixed (r := R) (h := H) (g := G) (fun q _ => congrFun mixedEq q)
      (fun q h => (words q (topTree_not_message h)).symm)).1
  have carry (p : P) : offerCarry t p = offerCarry u p := by
    change offerCarryOf R H p = offerCarryOf u.val.2.1.1 G p
    rw [← raw]
    exact offerCarryOf_congr scheduled dir p
  have higher (p : P) : (∃ x : Paid, x.p = p ∧ EligiblePaid R H x) =
      (∃ x : Paid, x.p = p ∧ EligiblePaid R G x) :=
    propext (exists_congr fun x => and_congr_right fun _ => eligiblePaid_iff_of_schedule scheduled dir x)
  refine ⟨?_, raw, ?_, dir, chain, ?_, ?_⟩
  · change (normalized R H).getD (0,0) = (normalized u.val.2.1.1 G).getD (0,0)
    rw [← raw, pair]
  · change U S H = U (rowValue a Q input (movedRow a Q input u)).1 G
    rw [← seed]
    exact deep
  · funext p
    change observed p (ordinaryZeros S H p) H (jointOwnerStartAt input p (offerCarry t p))
      (∃ x : Paid, x.p = p ∧ EligiblePaid R H x) =
      observed p (ordinaryZeros (rowValue a Q input (movedRow a Q input u)).1 G p) G
        (jointOwnerStartAt input p (offerCarry u p))
        (∃ x : Paid, x.p = p ∧ EligiblePaid u.val.2.1.1 G x)
    rw [← raw, ← seed, carry, higher]
    unfold observed
    rw [focus, vectors]
  · funext p
    change vectorAt p (ordinaryZeros S H p) H =
      vectorAt p (ordinaryZeros (rowValue a Q input (movedRow a Q input u)).1 G p) G
    rw [← seed]
    exact vectors p

theorem seededSharedKeyBytes :
    letI := seededMemberTab a Q input
    SharedKeyBytes input (seededPinnedData a Q input desks b₀ d menu) f (bank a Q) Q
      (seededPaidTag a Q input b₀) := by
  letI := seededMemberTab a Q input
  exact sharedKeyBytes_of_receiptAgreement input (seededPinnedData a Q input desks b₀ d menu)
    f (bank a Q) Q (seededPaidTag a Q input b₀)
    (seededReceiptAgreement a Q input b₀ desks d f menu)

theorem seededIssuedEvidence
    (sites : ∀ sk b, request (installationSeed sk) b ∈ domain a Q)
    (back : LocalPool (Rows (seededTags a Q input) a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N)) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    (inside : trialSites a Q ⊆ domain a Q) :
    letI := seededMemberTab a Q input
    IssuedEvidence (directRows (sharedData input (seededPinnedData a Q input desks b₀ d menu) f
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)) (bank a Q))
      Q sites back inside := by
  letI := seededMemberTab a Q input
  exact issuedEvidence_of_sharedTests input (seededPinnedData a Q input desks b₀ d menu) f
    (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input) sites back inside
    (messages a Q) (seededSharedKeyBytes a Q input b₀ desks d f menu)
    (seededSharedTests a Q input b₀ desks d f menu sites back inside)

#print axioms seededIssuedEvidence
#print axioms seededPaidTag_same_words
#print axioms seededReceiptAgreement
#print axioms seededSharedKeyBytes
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
