import ReaderHT3InputTag2752
import Uniform2752NonceMixedReached
import Uniform2752NonceNormalizedStart
import Uniform2752NonceOwnerActive
import ReaderInstalledRead2752
import ReaderMeasureMask2752
import ReaderMeasureSnapshotPosterior2752

/-! Fit the exact public reads of the reached owner to the shifted focused hash. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Signer.Scan
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2754.Images (RawTable request untouched)
open _root_.Alias29.U2754.Images.Bank renaming book → bankBook
open Alias29.Images.Tree (seed128)
open Alias29.Contest (extend)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift rowDecisions Payload)
open Uniform2752.Reader.FocusedOwner (E focus)
open Uniform2752.Reader.PM (quarter_book mask Nonces packets tupleCells packetRow)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.PlaceLayers (allSched total treesL)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter phiShift_at_zero deepZeros)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (ownerCarry clearAt mem_keep_decisions_iff leaves q_end)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Short2755.Primary.RootGame.Alias29.Census (keep)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low DCell deepQuery deep_low cellVal)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (class_cell isQuarter packed ring_inj treeKind)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered renaming focused → focusedEntryAt
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (publicAt canonical atOne)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (request_low)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2900000

def focusedOwnerHash {D : Finset Query} (p : Place) (y : Tables D) : Hash :=
  Owner.extend p (focus E p (fun j => y ((layoutDeep D).leaf.block p j)))

theorem focused_public_eq_of_fitted_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (fixed : DirectGate.Fixed src.menu) {p : Place} {q : Query}
    (pub : publicAt p q) :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) q = trial.h q := by
  let d : ↥(domain a Q) := ⟨q,bank a Q (_root_.Alias29.U2754.Images.Bank.included pub.1.1)⟩
  let j : (layoutDeep (domain a Q)).leaf.J p := ⟨d,pub.2⟩
  have coord : ((layoutDeep (domain a Q)).leaf.block p j).val = q := rfl
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
    rintro ⟨r,_,eq⟩
    have low := pub.1.2.1
    rw [← eq] at low
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
    omega
  have kept : E p q := Or.inl off
  calc
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) q =
        shift a Q seed u.posteriorOrdinary d := by
      unfold focusedOwnerHash
      rw [← coord, Owner.on_row, focus, coord, if_pos kept] <;> rfl
    _ = u.posteriorOrdinary d :=
      phiShift_off_quarter _ (quarter_book (bank a Q)) _ _ d off
    _ = u.reference (bank a Q) q := (u.reference_on_row (bank a Q) d pub.2).symm
    _ = trial.h q := by
      rw [← ref q pub.1]
      obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
      exact (DirectGate.read attached keep (bank a Q)
        (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) pub.1).symm

theorem focused_public_eq_of_fitted (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu) {p : Place} {q : Query}
    (pub : publicAt p q) :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) q = trial.h q :=
  focused_public_eq_of_fitted_of_direct a Q u seed src fit (fun q _ => congrFun ref q) fixed pub

private theorem reference_on_deep {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (d : DCell) :
    u.reference hb (deepQuery d) = u.posteriorOrdinary ⟨deepQuery d,hb (_root_.Alias29.U2754.Images.Bank.included rfl)⟩ := by
  let q : ↥D := ⟨deepQuery d,hb (_root_.Alias29.U2754.Images.Bank.included rfl)⟩
  have low : (deepQuery d).2.toNat % 256 = 231 := by
    simp only [deepQuery,BitVec.toNat_ofNat]
    change (cellVal d % 2^512) % 256 = 231
    rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
    exact deep_low d
  have off : ∀ i, request (seed128 0) i ≠ q.val := by
    intro i eq
    have tag := request_low (seed128 0) i
    change request (seed128 0) i = deepQuery d at eq
    rw [eq,low] at tag
    omega
  change u.reference hb q.val = u.posteriorOrdinary q
  rw [u.reference_eq_extend hb,extend,dif_pos q.property]
  exact untouched (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary q off

theorem shiftedZeros_eq_ordinary {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) (seed : SeedWords) {S : Loc → BitVec 256}
    (sameSeed : ∀ l, form l = .seed → seed l = S l) (p : Place) :
    deepZeros D seed u.posteriorOrdinary p = ordinaryZeros S (u.reference hb) p := by
  let h := extend D ∅ (mask u.posteriorOrdinary)
  have labels : U seed h = U S (u.reference hb) := by
    refine (seed_congr seed S h sameSeed).trans (labels_eq S h _ ?_)
    intro l _ _
    let d : DCell := (l, operands (U S h) l)
    have mem : deepQuery d ∈ D := hb (_root_.Alias29.U2754.Images.Bank.included rfl)
    change h (deepQuery d) = u.reference hb (deepQuery d)
    rw [show h (deepQuery d) = mask u.posteriorOrdinary ⟨deepQuery d,mem⟩ from
      by simp only [h,extend,dif_pos mem], mask_deep_query]
    exact (reference_on_deep u hb d).symm
  unfold deepZeros ordinaryZeros
  rw [show U seed (extend D ∅ (mask u.posteriorOrdinary)) = U S (u.reference hb) from labels]

private theorem focusedOwnerHash_on_cell {D : Finset Query} (y : Tables D) (p : Place)
    (d : ↥D) (row : row2752 d.val = some (.leaf p)) (kept : E p d.val) :
    focusedOwnerHash p y d.val = y d := by
  let j : (layoutDeep D).leaf.J p := ⟨d,row⟩
  have coord : ((layoutDeep D).leaf.block p j).val = d.val := rfl
  unfold focusedOwnerHash
  rw [← coord,Owner.on_row,focus,coord,if_pos kept] <;> rfl

private theorem shiftedOwner_middle (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    (p : Place) (r : Ring) (pos : r.p = widen (packed p))
    (low : r.row = 0 ∨ r.degree.val < 7) {S : Loc → BitVec 256} :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) (ringQuery r) =
      focusedEntryAt p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery r) := by
  let d : ↥(domain a Q) := ⟨ringQuery r,bank a Q (_root_.Alias29.U2754.Images.Bank.included rfl)⟩
  have row : row2752 (ringQuery r) = some (.leaf p) := by
    obtain ⟨P,j,i,e,n,x,y⟩ := r
    change P = widen (packed p) at pos
    subst P
    exact Atom.row p (.ring j i e n x y)
  have off : ¬ ∃ s, isQuarter s ∧ ringQuery s = ringQuery r := by
    rintro ⟨s,quarter,same⟩
    have eq := ring_inj same
    subst s
    rcases low with row0 | deg
    · exact (show (0 : Fin 2).val ≠ 1 by decide) ((congrArg Fin.val row0).symm.trans quarter.2.1)
    · exact (Nat.ne_of_lt deg) quarter.2.2
  calc
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) (ringQuery r) =
        shift a Q seed u.posteriorOrdinary d :=
      focusedOwnerHash_on_cell _ p d row (.inl off)
    _ = u.posteriorOrdinary d :=
      phiShift_off_quarter _ (quarter_book (bank a Q)) _ _ d off
    _ = u.reference (bank a Q) (ringQuery r) := (u.reference_on_row (bank a Q) d row).symm
    _ = focusedEntryAt p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery r) :=
      (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inr ⟨r,pos,low,rfl⟩)).symm

private theorem shiftedOwner_quarter (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {S : Loc → BitVec 256} (sameSeed : ∀ l, form l = .seed → seed l = S l)
    (p : Place) (j : Nonces p) :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
        (ringQuery (packets p (canonical p) j)) =
      focusedEntryAt p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery (packets p (canonical p) j)) := by
  let book := quarter_book (bank a Q)
  let d := tupleCells book p (canonical p) j
  let z := deepZeros (domain a Q) seed u.posteriorOrdinary p
  let e := tupleCells book p z j
  have base : row2752 d.val = some (.leaf p) := packetRow p (canonical p) j
  have moved : row2752 e.val = some (.leaf p) := packetRow p z j
  calc
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
        (ringQuery (packets p (canonical p) j)) = shift a Q seed u.posteriorOrdinary d :=
      focusedOwnerHash_on_cell _ p d base (.inr ⟨j,rfl⟩)
    _ = u.posteriorOrdinary e := phiShift_at_zero _ book seed _ p j
    _ = u.reference (bank a Q) (ringQuery (packets p z j)) :=
      (u.reference_on_row (bank a Q) e moved).symm
    _ = focusedEntryAt p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery (packets p (canonical p) j)) := by
      rw [show z = ordinaryZeros S (u.reference (bank a Q)) p from
        shiftedZeros_eq_ordinary u (bank a Q) seed sameSeed p,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedQuarter]

theorem shiftedOwner_dependency (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {S : Loc → BitVec 256} (sameSeed : ∀ l, form l = .seed → seed l = S l)
    (p : Place) (o : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Owner p) (t : Fin 6) (i : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Rank p t) (k : Option (Fin 7)) :
    let h := u.reference (bank a Q)
    let z := ordinaryZeros S h p
    let r := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt p z h) o t i k
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) (ringQuery r) =
      focusedEntryAt p z h (ringQuery r) := by
  intro h z r
  dsimp only [r,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency]
  by_cases lt : t.val < 2
  · rw [dif_pos lt]
    cases k with
    | none => exact shiftedOwner_middle a Q u seed p _ rfl (.inl rfl)
    | some d =>
      apply shiftedOwner_middle a Q u seed p _ rfl
      exact .inl rfl
  · rw [dif_neg lt]
    cases k with
    | none => exact shiftedOwner_quarter a Q u seed sameSeed p _
    | some d =>
      apply shiftedOwner_middle a Q u seed p _ rfl
      right
      change 6-d.val < 7
      omega

theorem ownerExitOne_of_fitted_offer (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameHash : x.h = trial.h)
    (start : LocalSeek x.p (result x .ht0).2.2
      (focusedEntry I x.p (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary))))
    (sameVector : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (canonical x.p) (focusedOwnerHash x.p (shift a Q seed u.posteriorOrdinary))) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    C.ownerExitOne x.p (ownerCarry (bank a Q) C x.p y)
      (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C
  let c := ownerCarry (bank a Q) C x.p y
  let b := focusedEntry I x.p c
  let g := focusedOwnerHash x.p y
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  have agree : ∀ q, publicAt x.p q → g q = x.h q := by
    intro q pub
    rw [sameHash]
    exact focused_public_eq_of_fitted a Q u seed src fit ref fixed pub
  obtain ⟨_,_,n,path,_,back⟩ := offer.mixedReturn (input := I) (g := g)
    (b := b) start high sameVector agree
  change Owner.first Owner.zeroExit g b
  exact ⟨n,atOne path.1 (backPC back) back.2⟩

/-- Replay the exact normalized endpoint using only public and observed-rank replies. -/
theorem ownerExitOne_of_observed_offer_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameHash : x.h = trial.h) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    let c := ownerCarry (bank a Q) C x.p y
    let b := focusedEntry I x.p c
    let z := physicalZeros x.sk x.h x.p
    let g := focusedOwnerHash x.p y
    LocalSeek x.p (result x .ht0).2.2 b →
    (∀ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p z x.h b True = some r →
      ∀ o t i k, r.present o t i →
        focusedEntryAt x.p z x.h (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k)) =
          g (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k))) →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C c b z g start ranks
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  obtain ⟨r,seen⟩ :=
    deterministic_normalized_observation I x v t b offer start high True trivial
  have checked : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checked x.p (focusedEntryAt x.p z x.h) b True
      (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.allowed (vectorAt x.p z x.h)) = some r := seen
  have replay : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checked x.p g b True (fun _ _ => True) = some r := by
    refine _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedReplay checked trivial ?_
    intro q valid
    refine ⟨?_,trivial⟩
    rcases valid with pub | ⟨o,t,i,k,mem,rfl⟩
    · calc
        focusedEntryAt x.p z x.h q = x.h q := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame z x.h (.inl pub)
        _ = g q := by
          rw [sameHash]
          exact (focused_public_eq_of_fitted_of_direct a Q u seed src fit ref fixed pub).symm
    · exact ranks r seen o t i k mem
  obtain ⟨n,atN,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome replay
  change Owner.first Owner.zeroExit g b
  exact ⟨n,atN.1⟩

theorem ownerExitOne_of_fitted_observed_offer (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameHash : x.h = trial.h) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    let c := ownerCarry (bank a Q) C x.p y
    let b := focusedEntry I x.p c
    let z := physicalZeros x.sk x.h x.p
    let g := focusedOwnerHash x.p y
    LocalSeek x.p (result x .ht0).2.2 b →
    (∀ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p z x.h b True = some r →
      ∀ o t i k, r.present o t i →
        focusedEntryAt x.p z x.h (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k)) =
          g (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k))) →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) :=
  ownerExitOne_of_observed_offer_of_direct a Q I u seed src fit
    (fun q _ => congrFun ref q) fixed offer sameHash

private theorem ordinaryZeros_eq_of_deep_reads {h g : Hash} (S : Loc → BitVec 256) (p : Place)
    (deep : ∀ d : DCell, h (deepQuery d) = g (deepQuery d)) :
    ordinaryZeros S h p = ordinaryZeros S g p := by
  have labels : U S h = U S g := by
    apply labels_eq S h g
    intro l _ _
    exact deep (l, operands (U S h) l)
  unfold ordinaryZeros
  rw [labels]

private theorem owner_rank_reads_eq {h g : Hash} (S : Loc → BitVec 256) (p : Place)
    (deep : ∀ d : DCell, h (deepQuery d) = g (deepQuery d))
    (ring : ∀ r : Ring, h (ringQuery r) = g (ringQuery r)) :
    vectorAt p (ordinaryZeros S h p) h = vectorAt p (ordinaryZeros S g p) g ∧
      ∀ r : Ring, focusedEntryAt p (ordinaryZeros S h p) h (ringQuery r) =
        focusedEntryAt p (ordinaryZeros S g p) g (ringQuery r) := by
  have zeros := ordinaryZeros_eq_of_deep_reads S p deep
  constructor
  · rw [zeros]
    unfold vectorAt
    simp only [ring]
  · intro r
    rw [zeros]
    unfold focusedEntryAt
    split
    · exact ring _
    · split
      · exact ring r
      · rfl

theorem reference_shiftedOwner_vector (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords) (p : Place) :
    let h := u.reference (bank a Q)
    let g := focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
    vectorAt p (canonical p) g = vectorAt p (ordinaryZeros seed h p) h := by
  intro h g
  let z := ordinaryZeros seed h p
  let f := focusedEntryAt p z h
  have same : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.LeafStable p (fun r => g (ringQuery r)) (fun r => f (ringQuery r)) :=
    fun r pos low => shiftedOwner_middle (S := seed) a Q u seed p r pos low
  have tuple : (fun i => g (ringQuery (packets p (canonical p) i))) =
      (fun i => f (ringQuery (packets p (canonical p) i))) :=
    funext (shiftedOwner_quarter (S := seed) a Q u seed (fun _ _ => rfl) p)
  refine Eq.trans (b := vectorAt p (canonical p) f) ?_ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector z h)
  rw [vectorAt,vectorAt,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.leafLabels same,tuple]

#print axioms reference_shiftedOwner_vector

theorem placed_shiftedOwner_vector (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords) (p : Place) :
    let h := u.placed (bank a Q)
    let g := focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
    vectorAt p (ordinaryZeros seed h p) h = vectorAt p (canonical p) g := by
  intro h g
  have deep (d : DCell) : h (deepQuery d) = u.reference (bank a Q) (deepQuery d) := by
    have low : (deepQuery d).2.toNat % 256 = 231 := by
      simp only [deepQuery,BitVec.toNat_ofNat]
      change (cellVal d % 2^512) % 256 = 231
      rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
      exact deep_low d
    exact placed_eq_reference_of_other_byte u (bank a Q) (by omega) (by omega)
  have ring (r : Ring) : h (ringQuery r) = u.reference (bank a Q) (ringQuery r) := by
    have low : (ringQuery r).2.toNat % 256 = 231 := by
      simpa only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound] using ring_low r
    exact placed_eq_reference_of_other_byte u (bank a Q) (by omega) (by omega)
  exact (owner_rank_reads_eq seed p deep ring).1.trans
    (reference_shiftedOwner_vector a Q u seed p).symm

#print axioms placed_shiftedOwner_vector

theorem undo_placed_owner_requests {D : Finset Query}
    (I : Input legacy2752.sizes .sign) (raw : RawTable) (H : Hash) (hb : bankBook ⊆ D)
    (owner : SignedRow.PointOwner) :
    let g := (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb
    let Y := SignedRow.PointOwner.offers I owner raw g
    let Z := SignedRow.PointOwner.offers I owner raw H
    Y.table g = Z.table H ∧ Y.requests g = Z.requests H ∧ Y.quarter g = Z.quarter H := by
  intro g Y Z
  have read (q : Query) (one : q.1 = 0) (low : q.2.toNat % 256 ≠ 1) : g q = H q := by
    refine undo_placed_read_off_coefficients raw H hb ⟨q,hb (_root_.Alias29.U2754.Images.Bank.included one)⟩ ?_
    intro a eq
    have tag := request_low (seed128 0) a
    rw [eq] at tag
    exact low tag
  have direct (q : Query) (hq : DirectGate.Direct q) : g q = H q := by
    apply read q hq.1
    rcases hq.2.1 with four | zero <;> omega
  have scheduled : TopReplay.Scheduled raw H g := by
    intro q seen k kind
    exact Uniform2752.Reader.PM.UpperWalk.undoPlaced raw H hb q k kind
  have same : Y = Z := SignedRow.PointOwner.offers_eq I owner scheduled direct
  rw [same]
  have deep (d : DCell) : g (deepQuery d) = H (deepQuery d) := by
    apply read _ rfl
    have low : (deepQuery d).2.toNat % 256 = 231 := by
      simp only [deepQuery,BitVec.toNat_ofNat]
      change (cellVal d % 2^512) % 256 = 231
      rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
      exact deep_low d
    omega
  have ring (r : Ring) : g (ringQuery r) = H (ringQuery r) := by
    apply read _ rfl
    have low : (ringQuery r).2.toNat % 256 = 231 := by
      simpa only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound] using ring_low r
    omega
  have zeros (p : Place) := ordinaryZeros_eq_of_deep_reads Z.seed p deep
  have vectors : Z.vector g = Z.vector H := by
    funext p
    exact (owner_rank_reads_eq Z.seed p deep ring).1
  have focus (p : Place) :
      focusedEntryAt p (ordinaryZeros Z.seed g p) g =
        focusedEntryAt p (ordinaryZeros Z.seed H p) H := by
    funext q
    rw [zeros p]
    unfold focusedEntryAt
    split
    · exact ring _
    · split
      next supported =>
        rcases supported with pub | ⟨r,_,_,rfl⟩
        · exact direct q pub.1
        · exact ring r
      · rfl
  have tables : Z.table g = Z.table H := by
    funext p
    unfold SignedRow.PointOwner.table _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed
    have vector : vectorAt p (ordinaryZeros Z.seed g p) g =
        vectorAt p (ordinaryZeros Z.seed H p) H := congrFun vectors p
    rw [focus p,vector]
  have requests : Z.requests g = Z.requests H := by
    unfold SignedRow.PointOwner.requests
    rw [tables,vectors]
  refine ⟨tables,requests,?_⟩
  funext r
  simp only [SignedRow.PointOwner.quarter,requests,tables,zeros]

theorem undo_placed_installed_menu_eq {D : Finset Query}
    (I : Input legacy2752.sizes .sign) (raw : RawTable) (H : Hash) (hb : bankBook ⊆ D)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    let g := (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb
    SignedRow.AllRow.menu I hb raw owner baseMenu g =
      SignedRow.AllRow.menu I hb raw owner baseMenu H := by
  intro g
  obtain ⟨_,cache,quarters⟩ := undo_placed_owner_requests I raw H hb owner
  obtain ⟨pair,topScan⟩ := undo_placed_normalized_top raw H hb
  have roots : SignedRow.AllRow.roots raw g = SignedRow.AllRow.roots raw H := by
    unfold SignedRow.AllRow.roots
    rw [pair]
    refine (rootCells_packet_congr (h := H) (g := g) ?_).1
    intro q member
    have tree : treeKind (classifyQuery q) := by
      simp only [rootCells,Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl
      · rw [classify_merge]; trivial
      · rw [(classify_repeat _).1]; trivial
      · rw [(classify_repeat _).2]; trivial
    have cell := class_cell (q := q) (.inr tree)
    refine undo_placed_read_off_coefficients raw H hb ⟨q,hb (_root_.Alias29.U2754.Images.Bank.included cell.1)⟩ ?_
    intro b equal
    have coefficient := request_low (seed128 0) b
    rw [equal] at coefficient
    rcases cell.2 with low | low <;> omega
  have packet : (Uniform2752.Reader.PM.UpperWalk.undo raw g D).packet hb =
      (Uniform2752.Reader.PM.UpperWalk.undo raw H D).packet hb := by
    rw [SignedRow.AllRow.undoPacket hb raw g,SignedRow.AllRow.undoPacket hb raw H,
      undo_placed_mixed_eq raw H hb]
  unfold SignedRow.AllRow.menu
  simp only [cache,quarters,topScan,roots,packet]

theorem posteriorPlacedSourceWith_undo_eq
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    (raw : RawTable) (H : Hash) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    let u := Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)
    posteriorPlacedSourceWith a Q I u payload owner baseMenu =
      { menu := SignedRow.AllRow.menu I (bank a Q) raw {owner with seed := payload.1} baseMenu H
        seed := payload.1
        hash := u.placed (bank a Q)
        raw := raw
        salt := payload.2.1
        pair := (TopReplay.normalized raw H).getD (0,0) } := by
  intro u
  let X := {owner with seed := payload.1}
  let menu := SignedRow.AllRow.menu I (bank a Q) raw X baseMenu (u.placed (bank a Q))
  change ({ menu := {menu with chainPacket := u.packet (bank a Q)}
            seed := payload.1
            hash := u.placed (bank a Q)
            raw := raw
            salt := payload.2.1
            pair := (TopReplay.normalized raw (u.placed (bank a Q))).getD (0,0) } :
      ReturnChoice.Source Supplier.Var) = _
  have menus : menu = SignedRow.AllRow.menu I (bank a Q) raw X baseMenu H :=
    undo_placed_installed_menu_eq I raw H (bank a Q) X baseMenu
  rw [menus,(undo_placed_normalized_top raw H (bank a Q)).1] <;> rfl

theorem posteriorPlacedSourceWith_undo_eq_installed
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    (raw : RawTable) (H : Hash) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (coefficients : TopReplay.CoeffAt 0 raw H) (outside : ∀ q ∉ domain a Q, H q = 0) :
    let u := Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)
    posteriorPlacedSourceWith a Q I u payload owner baseMenu =
      { menu := SignedRow.AllRow.menu I (bank a Q) raw {owner with seed := payload.1} baseMenu H
        seed := payload.1
        hash := H
        raw := raw
        salt := payload.2.1
        pair := (TopReplay.normalized raw H).getD (0,0) } := by
  intro u
  rw [posteriorPlacedSourceWith_undo_eq,
    undo_placed_eq_installed raw H (bank a Q) coefficients outside]

theorem ownerExitOne_of_active_observation_of_reads (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (deep : ∀ d : DCell, src.hash (deepQuery d) = u.reference (bank a Q) (deepQuery d))
    (ring : ∀ r : Ring, src.hash (ringQuery r) = u.reference (bank a Q) (ringQuery r))
    (fixed : DirectGate.Fixed src.menu)
    (sameSeed : ∀ l, form l = .seed → seed l = src.seed l)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (active : src.ActiveObservation x.p (result x .ht0).2.2) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    let c := ownerCarry (bank a Q) C x.p y
    c.val = (result x .ht0).2.2 →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C c carry
  let b := focusedEntry I x.p c
  have seek : LocalSeek x.p (result x .ht0).2.2 b := by
    rw [← carry]
    exact focusedEntry_localSeek I x.p c
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  obtain ⟨s,input,U,e,start,sourceHigh,ordinary,seen⟩ := active
  obtain ⟨original,real,paid⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.snapshotOfReturned offer
  have fitted := fit
  obtain ⟨_,_,_,_,_,_,_,f,att,_,keep⟩ := fitted
  rw [← sameKey] at att
  rw [← sameHash] at keep
  have seen' : ∀ o t i, e.present o t i →
      ExaminedRank (f.menu src.menu src.hash) src.seed src.hash x.p o t i := seen
  have physical := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved att keep (bank a Q)
    (show DirectGate.Fixed (f.menu src.menu src.hash) from fixed) ordinary True.intro seen'
  have sourcePresent := (mixedAlignment paid real start sourceHigh physical).1
  refine ownerExitOne_of_observed_offer_of_direct a Q I u seed src fit ref fixed offer sameHash seek ?_
  intro r measured o t i k present
  have measuredPresent := (mixedAlignment paid real seek high measured).1
  have listed : e.present o t i := by
    rw [← sourcePresent,measuredPresent]
    exact present
  have dependency := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependencyEq (a := e)
    (fun o t d i mem => examinedVector att keep (bank a Q) (seen' o t i mem) d) listed k
  rw [dependency]
  refine (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedRank att keep (bank a Q) (seen' o t i listed) k).trans ?_
  obtain ⟨vectors,focused⟩ := owner_rank_reads_eq src.seed x.p deep ring
  rw [vectors,focused]
  exact (shiftedOwner_dependency a Q u seed sameSeed x.p o t i k).symm

theorem ownerExitOne_of_active_observation (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    (sameSeed : ∀ l, form l = .seed → seed l = src.seed l)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (active : src.ActiveObservation x.p (result x .ht0).2.2) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    let c := ownerCarry (bank a Q) C x.p y
    c.val = (result x .ht0).2.2 →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) :=
  ownerExitOne_of_active_observation_of_reads a Q I u seed src fit
    (fun q _ => congrFun ref q) (fun d => congrFun ref (deepQuery d))
    (fun r => congrFun ref (ringQuery r)) fixed sameSeed offer sameKey sameHash active

theorem reached_mem_shiftedKeep_of_reads (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (deep : ∀ d : DCell, src.hash (deepQuery d) = u.reference (bank a Q) (deepQuery d))
    (ring : ∀ r : Ring, src.hash (ringQuery r) = u.reference (bank a Q) (ringQuery r))
    (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber (trial.place m z) l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (sameSeed : ∀ l, form l = .seed → seed l = src.seed l)
    (obs : src.ReachedObservation (domain a Q)) :
    let d := rowDecisions a Q I u.posteriorOrdinary seed
    trial.place m z ∈ keep d.leaf d.branch d.suffix d.top := by
  intro d
  let y := shift a Q seed u.posteriorOrdinary
  let C := paidBase (bank a Q) I
  obtain ⟨r,_,atQ,trace,paid,_,_,clear,carry⟩ :=
    reached_paid_clear_carry_of_direct a Q I u seed reached ref fixed pack sameTop sameLower
  have source := obs trial m z reached _ rfl r atQ
    (ReturnChoice.Source.Receipt.callsOf trace) paid (atQ.active reached)
  have actualCarry : (ownerCarry (bank a Q) C r.x.p y).val = (result r.x .ht0).2.2 := by
    rw [atQ.place]
    exact carry
  have owner := ownerExitOne_of_active_observation_of_reads a Q I u seed src reached.fit ref deep ring fixed sameSeed
    r.offer atQ.sk atQ.hash source actualCarry
  exact (mem_keep_decisions_iff (bank a Q) C y (trial.place m z)).2
    ⟨clear,by simpa only [atQ.place] using owner⟩

theorem reached_mem_shiftedKeep (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : src.hash = u.reference (bank a Q)) (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber (trial.place m z) l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (sameSeed : ∀ l, form l = .seed → seed l = src.seed l)
    (obs : src.ReachedObservation (domain a Q)) :
    let d := rowDecisions a Q I u.posteriorOrdinary seed
    trial.place m z ∈ keep d.leaf d.branch d.suffix d.top :=
  reached_mem_shiftedKeep_of_reads a Q I u seed reached
    (fun q _ => congrFun ref q) (fun d => congrFun ref (deepQuery d))
    (fun r => congrFun ref (ringQuery r)) fixed pack sameTop sameLower sameSeed obs

theorem posteriorWins_mem_shiftedKeep (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place)
    (pack : u.packet (bank a Q) =
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).reference (bank a Q) q = u.reference (bank a Q) q)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).reference (bank a Q) q = u.reference (bank a Q) q)
    (win : (posteriorSourceWith a Q I u payload owner baseMenu).Wins (domain a Q) p) :
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    p ∈ keep d.leaf d.branch d.suffix d.top := by
  obtain ⟨trial,m,z,reached,place⟩ := win
  rw [← place]
  exact reached_mem_shiftedKeep a Q I u payload.1 reached rfl
    (posteriorSourceWith_fixed a Q I u payload owner baseMenu) pack sameTop
    (fun l i j => by simpa only [place] using sameLower l i j) (fun _ _ => rfl)
    (posteriorSourceWith_reachedObservation a Q I u payload owner baseMenu pack)

theorem posteriorWins_mem_shiftedKeep_of_trueReplies
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))))
    (win : (posteriorSourceWith a Q I u payload owner baseMenu).Wins (domain a Q) p) :
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    p ∈ keep d.leaf d.branch d.suffix d.top := by
  have bound (l : Layer) : treeNumber p l < treesL (layerNumber l).val := by
    have := p.2.1.isLt
    have := p.2.2.1.isLt
    have := p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,layerNumber] <;> omega
  have pack := packet_eq_undo_of_trueReplies u (bank a Q) (u.reference (bank a Q)) words
  refine posteriorWins_mem_shiftedKeep a Q I u payload owner baseMenu p pack ?_ ?_ win
  · intro i j
    exact undo_trueReplies_endpoint u (bank a Q) _ words 3 0 (by decide) (by decide) i j
  · intro l i j
    exact undo_trueReplies_endpoint u (bank a Q) _ words (layerNumber l).val (treeNumber p l)
      ((layerNumber l).isLt.trans (by decide)) (bound l) i j

theorem posteriorWins_of_active_clear_firstShot
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place) (m : Message)
    (pack : u.packet (bank a Q) =
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).reference (bank a Q) q = u.reference (bank a Q) q)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).reference (bank a Q) q = u.reference (bank a Q) q)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q payload.1 u.posteriorOrdinary))
    {trial : Trial Empty} :
    let src := posteriorSourceWith a Q I u payload owner baseMenu
    src.Fits (domain a Q) trial → src.menu.active p →
    Uniform2752.Digest.pick (Signer.TopTokens.mark src.pair)
      (trial.h (Alias29.Contest.SaltWire.index (Alias29.U2752.LogCap.tailEntry trial.sk m) trial.h 0)) =
      some p →
    src.Wins (domain a Q) p := by
  intro src fit active picked
  have fixed := posteriorSourceWith_fixed a Q I u payload owner baseMenu
  obtain ⟨x,d,w,v,shot,hash,launch,cut,eligible,past,meter,_⟩ :=
    metered_firstShot_ringCut_of_clear a Q I u payload.1 src trial fit rfl fixed pack
      sameTop p m sameLower clear picked
  have atPaid : src.menu.active x.p := by simpa only [shot.place] using active
  have observed := posteriorSourceWith_activeObservation a Q I u payload owner baseMenu eligible atPaid
  exact metered_firstShot_wins a Q fit fixed shot hash launch cut meter past active observed

theorem posteriorPlacedWins_of_active_clear_firstShot
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place) (m : Message)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q payload.1 u.posteriorOrdinary))
    {trial : Trial Empty} :
    let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
    src.Fits (domain a Q) trial → src.menu.active p → sourceFirstPick src m = some p →
    src.Wins (domain a Q) p := by
  intro src fit active picked
  have fixed := posteriorPlacedSourceWith_fixed a Q I u payload owner baseMenu
  have hit := (fitted_firstPick_eq fit m).trans picked
  obtain ⟨x,d,w,v,shot,hash,launch,cut,eligible,past,meter,_⟩ :=
    metered_firstShot_ringCut_of_placed_clear a Q I u payload.1 src trial fit
      rfl rfl fixed rfl p m clear hit
  have atPaid : src.menu.active x.p := by simpa only [shot.place] using active
  have observed := posteriorPlacedSourceWith_activeObservation a Q I u payload owner baseMenu
    eligible atPaid
  exact metered_firstShot_wins a Q fit fixed shot hash launch cut meter past active observed

theorem posteriorPlacedWins_mem_shiftedKeep
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place)
    (win : (posteriorPlacedSourceWith a Q I u payload owner baseMenu).Wins (domain a Q) p) :
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    p ∈ keep d.leaf d.branch d.suffix d.top := by
  let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
  have fixed : DirectGate.Fixed src.menu := posteriorPlacedSourceWith_fixed a Q I u payload owner baseMenu
  have pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) :=
    packet_eq_undo_of_trueReplies u (bank a Q) (u.placed (bank a Q)) (fun _ _ => rfl)
  have obs : src.ReachedObservation (domain a Q) := by
    intro trial m sig reached q key r atQ calls paid active
    have eligible := atQ.eligiblePaid reached (bank a Q) fixed pack
    exact posteriorPlacedSourceWith_activeObservation a Q I u payload owner baseMenu eligible active
  have direct (q : Query) (hq : DirectGate.Direct q) : src.hash q = u.reference (bank a Q) q :=
    placed_eq_reference_of_direct u (bank a Q) hq
  have deep (d : DCell) : src.hash (deepQuery d) = u.reference (bank a Q) (deepQuery d) := by
    have low : (deepQuery d).2.toNat % 256 = 231 := by
      simp only [deepQuery,BitVec.toNat_ofNat]
      change (cellVal d % 2^512) % 256 = 231
      rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
      exact deep_low d
    exact placed_eq_reference_of_other_byte u (bank a Q) (by omega) (by omega)
  have ring (r : Ring) : src.hash (ringQuery r) = u.reference (bank a Q) (ringQuery r) := by
    have low : (ringQuery r).2.toNat % 256 = 231 := by
      simpa only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound] using ring_low r
    exact placed_eq_reference_of_other_byte u (bank a Q) (by omega) (by omega)
  have bound (l : Layer) : treeNumber p l < treesL (layerNumber l).val := by
    have := p.2.1.isLt
    have := p.2.2.1.isLt
    have := p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,layerNumber] <;> omega
  obtain ⟨trial,m,z,reached,place⟩ := win
  rw [← place]
  refine reached_mem_shiftedKeep_of_reads a Q I u payload.1 reached direct deep ring fixed pack
    ?_ ?_ (fun _ _ => rfl) obs
  · intro i j
    exact undo_placed_endpoint u (bank a Q) 3 0 (by decide) (by decide) i j
  · intro l i j
    rw [place]
    exact undo_placed_endpoint u (bank a Q) (layerNumber l).val (treeNumber p l)
      ((layerNumber l).isLt.trans (by decide)) (bound l) i j

theorem posteriorPlacedWins_of_active_clear_after_digest_misses
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (p : Place) (m : Message) (i : ℕ) (room : i < 2^25)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q payload.1 u.posteriorOrdinary))
    {trial : Trial Empty} :
    let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
    src.Fits (domain a Q) trial → src.menu.active p →
      (∀ j < i, sourcePickAt src m j = none) → sourcePickAt src m i = some p →
      src.Wins (domain a Q) p := by
  intro src fit active prior hit
  have fixed := posteriorPlacedSourceWith_fixed a Q I u payload owner baseMenu
  refine placed_wins_after_digest_misses a Q I u payload.1 src fit rfl rfl fixed rfl
    p m i room prior hit clear active ?_
  intro x place eligible
  exact posteriorPlacedSourceWith_activeObservation a Q I u payload owner baseMenu
    eligible (by simpa only [place] using active)

theorem posteriorPlacedWins_iff_shiftedKeep_after_digest_misses
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (p : Place) (m : Message) (i : ℕ) (room : i < 2^25)
    {trial : Trial Empty} :
    let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    src.Fits (domain a Q) trial → src.menu.active p →
    (∀ j < i, sourcePickAt src m j = none) → sourcePickAt src m i = some p →
    (src.Wins (domain a Q) p ↔ p ∈ keep d.leaf d.branch d.suffix d.top) := by
  intro src d fit active prior hit
  constructor
  · exact posteriorPlacedWins_mem_shiftedKeep a Q I u payload owner baseMenu p
  · intro kept
    have clear := ((mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) I)
      (shift a Q payload.1 u.posteriorOrdinary) p).mp kept).1
    exact posteriorPlacedWins_of_active_clear_after_digest_misses a Q I u payload owner
      baseMenu p m i room clear fit active prior hit

#print axioms posteriorPlacedWins_of_active_clear_after_digest_misses
#print axioms posteriorPlacedWins_iff_shiftedKeep_after_digest_misses
theorem posteriorPlacedWins_iff_shiftedKeep_at_firstPick
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) (p : Place) (m : Message)
    {trial : Trial Empty} :
    let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    src.Fits (domain a Q) trial → src.menu.active p → sourceFirstPick src m = some p →
    (src.Wins (domain a Q) p ↔ p ∈ keep d.leaf d.branch d.suffix d.top) := by
  intro src d fit active hit
  constructor
  · exact posteriorPlacedWins_mem_shiftedKeep a Q I u payload owner baseMenu p
  · intro kept
    have clear := ((mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) I)
      (shift a Q payload.1 u.posteriorOrdinary) p).mp kept).1
    exact posteriorPlacedWins_of_active_clear_firstShot a Q I u payload owner baseMenu p m
      clear fit active hit

#print axioms posteriorPlacedWins_iff_shiftedKeep_at_firstPick
#print axioms posteriorPlacedWins_mem_shiftedKeep
#print axioms reached_mem_shiftedKeep_of_reads
#print axioms undo_placed_owner_requests
#print axioms undo_placed_installed_menu_eq
#print axioms posteriorPlacedSourceWith_undo_eq
#print axioms posteriorPlacedSourceWith_undo_eq_installed
#print axioms ownerExitOne_of_active_observation_of_reads
#print axioms ownerExitOne_of_observed_offer_of_direct
#print axioms posteriorPlacedWins_of_active_clear_firstShot
#print axioms posteriorWins_of_active_clear_firstShot
#print axioms focused_public_eq_of_fitted
#print axioms shiftedZeros_eq_ordinary
#print axioms shiftedOwner_dependency
#print axioms ownerExitOne_of_fitted_offer
#print axioms ownerExitOne_of_fitted_observed_offer
#print axioms ownerExitOne_of_active_observation
#print axioms reached_mem_shiftedKeep
#print axioms posteriorWins_mem_shiftedKeep
#print axioms posteriorWins_mem_shiftedKeep_of_trueReplies

end
end Uniform2752.Reader.Prep.Measure.Snapshot
