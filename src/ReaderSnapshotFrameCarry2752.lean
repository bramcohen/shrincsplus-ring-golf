import ReaderMeasureSeedFactory2752
import Uniform2752NonceCleanPair
import SignLogInstalledGridBackground2752
import ReaderPaidCylinder2752
import Uniform2752NonceAwayVector
import Uniform2752NonceDirectGate

/-! Compare the actual signing top pair and the cleaned posterior carry. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf Finset
open Alias29.U2752 (legacy2752 SignerLog Top)
open Alias29.U2752.Coupled (fillFree)
open Alias29.Contest (extend)
open Alias29.Images.Tree (seed128)
open Alias29.U2754.Images (Address Bank RawTable install request untouched)
open Uniform2752.Reader.PlaceLayers (cls cls_none cls_prfL)
open Uniform2752.Reader.PlaceTop (classify_prf)
open Alias29.U2752.MaskClasses
  (row2752 G2752 inG hG htOfKind kindRow offerAddr2752 placeOf posAddr)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open Alias29.U2752.LogHeap.Logical.Traverse (PaidRow heapPaid)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.Reader.PaidCylinder (PaidCell seenMap matches_seenMap)
open Uniform2752.Reuse.Mask.LogRows (Cylinders)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter)
open Uniform2752.Reader.PM (quarter_book)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open Uniform2752.Reader.ConcreteKernel (cleanTab)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (Payload carryOfTop carryOfTop_eq_pair shift)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (class_cell isQuarter treeKind)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (ringRowAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed scan scanTags treeList)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (request_low)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

theorem normalized_install {D : Finset Query} (sd : BitVec 128)
    (sites : ∀ p, request sd p ∈ D) (raw : RawTable) (x : Tables D) :
    normalized raw (extend D ∅ (install sd D sites raw x)) = normalized raw (extend D ∅ x) := by
  let H := extend D ∅ (install sd D sites raw x)
  let G := extend D ∅ x
  have same (q : Query) (off : ∀ p, request sd p ≠ q) : H q = G q := by
    by_cases inside : q ∈ D
    · simp only [H, G, extend, dif_pos inside]
      exact untouched sd D sites raw x ⟨q, inside⟩ off
    · simp only [H, G, extend, dif_neg inside]
  have leaf : mixed raw H = mixed raw G := by
    funext q
    unfold mixed Uniform2752.Reader.PM.UpperWalk.mix
    by_cases classified : (cls q).isSome
    · rw [if_pos classified, if_pos classified]
      apply same
      intro p eq
      have c : cls (request sd p) = none :=
        cls_prfL false p.1.1.val p.1.2.1.val p.1.2.2.val p.2.val sd
      rw [← eq, c] at classified
      cases classified
    · rw [if_neg classified, if_neg classified]
  refine (extra_scan_fixed (r := raw) (h := H) (g := G)
    (fun q _ => congrFun leaf q) ?_).1
  intro q mem
  have k := treeList (scan raw H) H (Top.scan_queries scanTags _) q mem
  have tag := (class_cell (q := q) (.inr k.1)).2
  have low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 :=
    tag.elim (fun l => .inl l.1) (fun r => .inr r.1)
  apply same
  intro p eq
  rw [← eq, request_low] at low
  omega

theorem reference_eq_extend {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) :
    u.reference hb =
      extend D ∅ (install (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary) := by
  funext q
  simp [Snapshot.reference, Snapshot.installed, Snapshot.posteriorOrdinary, Proposal.input, fillFree, extend]

theorem reference_on_row {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) (q : ↥D) {a : Uniform2752.Reuse.Mask.Addr}
    (row : row2752 q.val = some a) : u.reference hb q.val = u.posteriorOrdinary q := by
  rw [u.reference_eq_extend hb, extend, dif_pos q.property]
  refine untouched (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary q ?_
  intro z eq
  have kind : _root_.Alias29.U2752.PacketClassifier.classifyQuery (request (seed128 0) z) = .prf :=
    classify_prf false z.1.1.val z.1.2.1.val z.1.2.2.val z.2.val (seed128 0)
  have g : request (seed128 0) z ∈ G2752 := by
    simp [G2752, kind, inG]
  have no := hG _ g
  rw [eq, row] at no
  cases no

private theorem paidCell_off_quarter {D : Finset Query} {p : Place} {l : Layer}
    (j : PaidCell D p l) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = j.val.val := by
  rintro ⟨r,⟨⟨p',fit⟩,_,_⟩,eq⟩
  have row := j.property
  change row2752 j.val.val = some (addr (index (layerNumber l)).val p) at row
  rw [← eq, ringRowAt r fit.1] at row
  have impossible := Option.some.inj row
  cases l <;> cases impossible

theorem shift_paidCell_eq_reference (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    {p : Place} {l : Layer} (j : PaidCell (domain a Q) p l) :
    shift a Q s u.posteriorOrdinary j.val = u.reference (bank a Q) j.val.val := by
  change phiShift (domain a Q) (quarter_book (bank a Q)) s u.posteriorOrdinary j.val = _
  rw [phiShift_off_quarter _ _ _ _ _ (paidCell_off_quarter j)]
  exact (u.reference_on_row (bank a Q) j.val j.property).symm

theorem matches_paid_shift_iff (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    (p : Place) (l : Layer) (H : Hash) (qs : List Query) :
    Cylinders.matchesBlock (seenMap (domain a Q) p l H qs)
      (fun j => shift a Q s u.posteriorOrdinary j.val) ↔
      ∀ j : PaidCell (domain a Q) p l, j.val.val ∈ qs →
        u.reference (bank a Q) j.val.val = H j.val.val := by
  rw [matches_seenMap]
  simp only [shift_paidCell_eq_reference]

theorem paidRow_direct {p : Place} {l : Layer} {q : Query}
    (h : PaidRow p l q) : DirectGate.Direct q := by
  obtain ⟨zero,row⟩ := h
  cases ht : htOfKind (classifyQuery q) with
  | some a =>
    have tree : treeKind (classifyQuery q) := by
      generalize kind : classifyQuery q = k at ht ⊢
      cases k <;> simp_all [htOfKind, treeKind]
    have noChain : cls q = none := cls_none q (fun _ _ _ _ _ e => by
      simp [e, treeKind] at tree)
    have low := (class_cell (q := q) (.inr tree)).2
    exact ⟨zero,low.elim (fun a => .inl a.1) (fun a => .inr a.1),noChain⟩
  | none =>
    cases offered : offerOf q with
    | some o =>
      have tag : w0 q % 256 = 4 := by
        unfold offerOf at offered
        split_ifs at offered
        unfold offerWords at offered
        split at offered
        · rename_i key
          exact key.1
        · contradiction
      exact DirectGate.offer zero tag
    | none =>
      simp only [row2752, kindRow, ht, orElse_none, offerAddr2752, offered,
        Option.bind_none] at row
      cases src : placeOf (classifyQuery q) q with
      | none => simp [src] at row
      | some n =>
        simp only [src, Option.bind_some] at row
        unfold posAddr at row
        split at row
        · have impossible := Option.some.inj row
          cases l <;> cases impossible
        · contradiction

theorem matches_paid_shift_of_fitted (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (s : ReturnChoice.Source V) {w : Trial Empty}
    (fit : s.Fits (domain a Q) w)
    (ref : s.hash = u.reference (bank a Q)) (fixed : DirectGate.Fixed s.menu)
    {p target : Place} {l : Layer} (qs : List Query) (trace : heapPaid p l qs) :
    Cylinders.matchesBlock (seenMap (domain a Q) target l w.h qs)
      (fun j => shift a Q seed u.posteriorOrdinary j.val) := by
  apply (matches_paid_shift_iff a Q u seed target l w.h qs).mpr
  intro j hj
  rw [← ref]
  obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
  exact (DirectGate.read attached keep (bank a Q)
    (show DirectGate.Fixed (r.menu s.menu s.hash) from fixed)
    (paidRow_direct (trace j.val.val hj))).symm

theorem clean_pair_reference {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) :
    normalized u.raw (extend D ∅ (cleanTab u.posteriorOrdinary)) =
      normalized u.raw (u.reference hb) := by
  rw [SignedRow.clean_normalized, u.reference_eq_extend hb]
  exact (normalized_install (seed128 0) (Snapshot.cover hb 0) u.raw u.posteriorOrdinary).symm

theorem source_pair_carry (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (menu : Menu Supplier.Var) :
    carryOfTop u.raw u.posteriorOrdinary = fun s _ _ _ _ =>
      ⟨Top.markFor (posteriorSourceWith a Q input u payload owner menu).pair s.2.2.2.val,
        Top.token_lt _⟩ := by
  rw [carryOfTop_eq_pair, u.clean_pair_reference (bank a Q)] <;> rfl

#print axioms normalized_install
#print axioms source_pair_carry
#print axioms matches_paid_shift_iff
#print axioms matches_paid_shift_of_fitted

end
end Uniform2752.Reader.Prep.Measure.Snapshot
