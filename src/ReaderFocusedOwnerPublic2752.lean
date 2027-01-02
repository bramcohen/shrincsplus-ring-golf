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
open Alias29.U2752.Signer.Scan
open Alias29.U2752.MaskClasses (row2752)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2754.Images (request untouched)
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter packed ring_inj)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros)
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

theorem focused_public_eq_of_fitted (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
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
      rw [← ref.direct _ pub.1]
      obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
      exact (DirectGate.read attached keep (bank a Q)
        (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) pub.1).symm

private theorem reference_on_deep {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (d : DCell) :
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

namespace ReaderAgreement
variable {H h : Hash}

theorem ring (same : ReaderAgreement H h) (r : Ring) : H (ringQuery r) = h (ringQuery r) := by
  apply same.packet _ rfl
  simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound,ring_low]

theorem zeros (same : ReaderAgreement H h) (S : Loc → BitVec 256) (p : Place) :
    ordinaryZeros S H p = ordinaryZeros S h p := by
  have labels : U S H = U S h := by
    apply labels_eq
    intro l _ _
    let d : DCell := (l, operands (U S H) l)
    apply same.packet (deepQuery d) rfl
    change (cellVal d % 2^512) % 256 = 231
    rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
    exact deep_low d
  unfold ordinaryZeros
  rw [labels]

theorem vector (same : ReaderAgreement H h) (S : Loc → BitVec 256) (p : Place) :
    vectorAt p (ordinaryZeros S H p) H = vectorAt p (ordinaryZeros S h p) h := by
  rw [same.zeros S p]
  unfold vectorAt
  rw [show (fun r => H (ringQuery r)) = (fun r => h (ringQuery r)) from funext same.ring]
  congr 1
  funext i
  exact same.ring _

theorem focusedRing (same : ReaderAgreement H h) (S : Loc → BitVec 256) (p : Place) (r : Ring) :
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S H p) H (ringQuery r) =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S h p) h (ringQuery r) := by
  rw [same.zeros S p]
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused
  split
  · exact same.ring _
  · split
    · exact same.ring _
    · rfl

#print axioms ring
#print axioms zeros
#print axioms vector
#print axioms focusedRing
end ReaderAgreement

theorem shiftedZeros_eq_ordinary {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (seed : SeedWords) {S : Loc → BitVec 256}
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

private theorem shiftedOwner_middle (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    (p : Place) (r : Ring) (pos : r.p = widen (packed p))
    (low : r.row = 0 ∨ r.degree.val < 7) {S : Loc → BitVec 256} :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) (ringQuery r) =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S (u.reference (bank a Q)) p)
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
    _ = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery r) :=
      (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inr ⟨r,pos,low,rfl⟩)).symm

private theorem shiftedOwner_quarter (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {S : Loc → BitVec 256} (sameSeed : ∀ l, form l = .seed → seed l = S l)
    (p : Place) (j : Nonces p) :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
        (ringQuery (packets p (canonical p) j)) =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S (u.reference (bank a Q)) p)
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
    _ = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p (ordinaryZeros S (u.reference (bank a Q)) p)
        (u.reference (bank a Q)) (ringQuery (packets p (canonical p) j)) := by
      rw [show z = ordinaryZeros S (u.reference (bank a Q)) p from
        shiftedZeros_eq_ordinary u (bank a Q) seed sameSeed p,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedQuarter]

theorem shiftedOwner_vector (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords) (p : Place) :
    let h := u.reference (bank a Q)
    let g := focusedOwnerHash p (shift a Q seed u.posteriorOrdinary)
    vectorAt p (canonical p) g = vectorAt p (ordinaryZeros seed h p) h := by
  intro h g
  let z := ordinaryZeros seed h p
  let f := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z h
  have same : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.LeafStable p (fun r => g (ringQuery r)) (fun r => f (ringQuery r)) :=
    fun r pos low => shiftedOwner_middle (S := seed) a Q u seed p r pos low
  have tuple : (fun i => g (ringQuery (packets p (canonical p) i))) =
      (fun i => f (ringQuery (packets p (canonical p) i))) :=
    funext (shiftedOwner_quarter (S := seed) a Q u seed (fun _ _ => rfl) p)
  refine Eq.trans (b := vectorAt p (canonical p) f) ?_ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector z h)
  rw [vectorAt,vectorAt,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.leafLabels same,tuple]

#print axioms shiftedOwner_vector

theorem shiftedOwner_dependency (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {S : Loc → BitVec 256} (sameSeed : ∀ l, form l = .seed → seed l = S l)
    (p : Place) (o : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Owner p) (t : Fin 6) (i : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Rank p t) (k : Option (Fin 7)) :
    let h := u.reference (bank a Q)
    let z := ordinaryZeros S h p
    let r := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt p z h) o t i k
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) (ringQuery r) =
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z h (ringQuery r) := by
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

theorem ownerExitOne_of_fitted_offer (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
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
theorem ownerExitOne_of_fitted_observed_offer (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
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
        _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p z x.h (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k)) =
          g (ringQuery (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency (vectorAt x.p z x.h) o t i k))) →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C c b z g start ranks
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  obtain ⟨r,seen⟩ :=
    deterministic_normalized_observation I x v t b offer start high True trivial
  have checked : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checked x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p z x.h) b True
      (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.allowed (vectorAt x.p z x.h)) = some r := seen
  have replay : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checked x.p g b True (fun _ _ => True) = some r := by
    refine _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedReplay checked trivial ?_
    intro q valid
    refine ⟨?_,trivial⟩
    rcases valid with pub | ⟨o,t,i,k,mem,rfl⟩
    · calc
        _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p z x.h q = x.h q := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame z x.h (.inl pub)
        _ = g q := by
          rw [sameHash]
          exact (focused_public_eq_of_fitted a Q u seed src fit ref fixed pub).symm
    · exact ranks r seen o t i k mem
  obtain ⟨n,atN,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome replay
  change Owner.first Owner.zeroExit g b
  exact ⟨n,atN.1⟩

theorem ownerExitOne_of_active_observation (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : ReaderAgreement src.hash (u.reference (bank a Q)))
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
  refine ownerExitOne_of_fitted_observed_offer a Q I u seed src fit ref fixed offer sameHash seek ?_
  intro r measured o t i k present
  have measuredPresent := (mixedAlignment paid real seek high measured).1
  have listed : e.present o t i := by
    rw [← sourcePresent,measuredPresent]
    exact present
  have dependency := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependencyEq (a := e)
    (fun o t d i mem => examinedVector att keep (bank a Q) (seen' o t i mem) d) listed k
  rw [dependency]
  refine (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedRank att keep (bank a Q) (seen' o t i listed) k).trans ?_
  rw [ref.vector src.seed x.p, ref.focusedRing src.seed x.p]
  exact (shiftedOwner_dependency a Q u seed sameSeed x.p o t i k).symm

theorem reached_mem_shiftedKeep (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : ReaderAgreement src.hash (u.reference (bank a Q))) (fixed : DirectGate.Fixed src.menu)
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
    reached_paid_clear_carry a Q I u seed reached ref fixed pack sameTop sameLower
  have source := obs trial m z reached _ rfl r atQ
    (ReturnChoice.Source.Receipt.callsOf trace) paid (atQ.active reached)
  have actualCarry : (ownerCarry (bank a Q) C r.x.p y).val = (result r.x .ht0).2.2 := by
    rw [atQ.place]
    exact carry
  have owner := ownerExitOne_of_active_observation a Q I u seed src reached.fit ref fixed sameSeed
    r.offer atQ.sk atQ.hash source actualCarry
  exact (mem_keep_decisions_iff (bank a Q) C y (trial.place m z)).2
    ⟨clear,by simpa only [atQ.place] using owner⟩

theorem wins_mem_undoKeep (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign) {V : Type} (src : ReturnChoice.Source V)
    (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (obs : src.ReachedObservation (domain a Q)) (p : Place)
    (win : src.Wins (domain a Q) p) :
    let u := Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)
    let d := rowDecisions a Q I u.posteriorOrdinary src.seed
    p ∈ keep d.leaf d.branch d.suffix d.top := by
  intro u d
  obtain ⟨trial,m,z,reached,place⟩ := win
  rw [← place]
  exact reached_mem_shiftedKeep a Q I u src.seed reached
    (undo_agreement (bank a Q) src.raw src.hash) fixed pack
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) obs

#print axioms wins_mem_undoKeep

theorem posteriorWins_mem_shiftedKeep (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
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
  exact reached_mem_shiftedKeep a Q I u payload.1 reached (ReaderAgreement.refl _)
    (posteriorSourceWith_fixed a Q I u payload owner baseMenu) pack sameTop
    (fun l i j => by simpa only [place] using sameLower l i j) (fun _ _ => rfl)
    (posteriorSourceWith_reachedObservation a Q I u payload owner baseMenu pack)

theorem posteriorWins_mem_shiftedKeep_of_trueReplies
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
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
