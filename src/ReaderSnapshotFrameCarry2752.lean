import ReaderMeasureSeedFactory2752
import Uniform2752NonceCleanPair
import SignLogInstalledGridBackground2752
import ReaderPaidCylinder2752
import Uniform2752NonceAwayVector
import Uniform2752NonceDirectGate
import SignLogRetainedTopQuery2752
import Uniform2752NonceBuilderSchedule
import Uniform2752NonceBuilderAcross
import Uniform2752NonceBuilderShared
import Uniform2752NonceMemberCarry

/-! Compare the actual signing top pair and the cleaned posterior carry. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Top renaming markFor → markForLeaf
open Alias29.U2752.Coupled (fillFree)
open Alias29.Contest (extend)
open Alias29.Images.Tree (seed128 htN)
open Alias29.U2754.Images (Address RawTable install request scatter select untouched)
open _root_.Alias29.U2754.Images.Bank renaming book → bankBook
open Uniform2752.Reader.PlaceLayers
  (cls clsK cls_none cls_prfL idxL treesL treesL_le chainsL widthL plainL allSched
    allSched_occurrence allSched_zero_occurs_iff allSched_tp allSched_cls total allTrees all_placed allTrees_step_zero_mem
    pairL stepL)
open Uniform2752.Reader.PlaceTop (classify_prf)
open Uniform2752.Reader.Program (queryList)
open Alias29.U2752.MaskClasses
  (row2752 G2752 inG hG htOfKind kindRow offerAddr2752 placeOf posAddr)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Alias29.U2752.PacketClassifier (classifyQuery classify_chain)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open Alias29.U2752.LogHeap.Logical.Traverse (PaidRow heapPaid treeNumber)
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TaggedLeaf Paid Launch Entry)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Search input result)
open Alias29.U2752.SignerLog.Scan.TargetStages (readTarget rowIndex successPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open Alias29.U2752.Signer.Scan.Attached.Route (row)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain (oneBlock)
open Alias29.U2752.LogHeap.Logical (source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.Reader.PaidCylinder (PaidCell seenMap matches_seenMap paidHit paid_record_with_rows)
open Uniform2752.Reuse.Mask.LogRows
  (Cylinders endpoint leaves fullBlock paidVisit project q_end stop storesTri tau threeWords J_HT3 topPacket)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter)
open Uniform2752.Reader.PM (quarter_book)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open Uniform2752.Reader.ConcreteKernel (cleanTab)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (Payload carryOfTop carryOfTop_eq_pair shift)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (class_cell chainKind isQuarter treeKind)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (ringRowAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized keptScan mixed scan scanTags treeList Scheduled CoeffAt)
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
  have k := treeList (scan raw H) H (_root_.Alias29.U2752.Top.scan_queries scanTags _) q mem
  have tag := (class_cell (q := q) (.inr k.1)).2
  have low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 :=
    tag.elim (fun l => .inl l.1) (fun r => .inr r.1)
  apply same
  intro p eq
  rw [← eq, request_low] at low
  omega

theorem reference_eq_extend {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) :
    u.reference hb =
      extend D ∅ (install (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary) := by
  funext q
  simp [Snapshot.reference, Snapshot.installed, Snapshot.posteriorOrdinary, Proposal.input, fillFree, extend]

private theorem request_kind (sd : BitVec 128) (z : Address) :
    classifyQuery (request sd z) = .prf :=
  classify_prf false z.1.1.val z.1.2.1.val z.1.2.2.val z.2.val sd

private theorem reference_off_requests {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (q : ↥D)
    (off : ∀ z, request (seed128 0) z ≠ q.val) :
    u.reference hb q.val = u.posteriorOrdinary q := by
  rw [u.reference_eq_extend hb, extend, dif_pos q.property]
  exact untouched (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary q off

theorem reference_on_row {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) (q : ↥D) {a : Uniform2752.Reuse.Mask.Addr}
    (row : row2752 q.val = some a) : u.reference hb q.val = u.posteriorOrdinary q := by
  apply u.reference_off_requests hb q
  intro z eq
  have g : request (seed128 0) z ∈ G2752 := by
    simp [G2752, request_kind, inG]
  have no := hG _ g
  rw [eq, row] at no
  cases no

abbrev endpointClass (l n : ℕ) (i : Fin (leaves l)) (j : Fin 3) : ℕ :=
  idxL l n i.val (18 + l % 2 + j.val) (stop l)

theorem cls_endpoint (l n : ℕ) (hl : l < 4) (hn : n < treesL l)
    (i : Fin (leaves l)) (j : Fin 3) :
    cls (q_end l n i j) = some (endpointClass l n i j) := by
  let c := 18 + l % 2 + j.val
  have jlt := j.isLt
  have nh : n < 2^64 := by have := treesL_le l; omega
  have ih : i.val < htN l := by
    have hi := i.isLt
    interval_cases l <;> exact hi
  have i4096 : i.val < 4096 := by
    have hi := i.isLt
    interval_cases l <;> norm_num [leaves] at hi <;> omega
  have c32 : c < 32 := by dsimp [c]; omega
  have cc : c < chainsL l := by
    interval_cases l <;> norm_num [c, chainsL, plainL] <;> omega
  have step : stop l + 1 < widthL l c := by
    interval_cases l <;> simp [stop, widthL, c] <;> omega
  have st : stop l < 128 := by unfold stop; split <;> omega
  change cls ((Alias29.U2752.ChainDigit.Address.mk l n i.val c).query (stop l) 0) =
    some (idxL l n i.val c (stop l))
  unfold cls
  rw [classify_chain _ _ _ hl st]
  dsimp only
  rw [Nat.mod_eq_of_lt nh, Nat.mod_eq_of_lt i4096, Nat.mod_eq_of_lt c32]
  exact if_pos ⟨hl,hn,ih,cc,step⟩

private theorem getD_zero_replicate (c k : ℕ) :
    (List.replicate c (0 : Node)).getD k 0 = 0 := by
  induction c generalizing k with
  | zero => cases k <;> rfl
  | succ c ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (List.replicate c (0 : Node)).getD k 0 = 0
      exact ih k

theorem zero_step_eq_endpoint (l n : ℕ) (i : Fin (leaves l)) (j : Fin 3) :
    stepL l n i.val (18 + l % 2 + j.val) (stop l)
      (List.replicate (18 + l % 2 + j.val) 0) 0 = q_end l n i j := by
  let c := 18 + l % 2 + j.val
  have folded : ¬ c < plainL l := by
    unfold plainL
    split <;> (dsimp [c]; omega)
  have zeroPair : pairL l c (stop l) (List.replicate c 0) = (0,0) := by
    simp only [pairL, Alias29.U2752.VerifyChains.Fold.fromList,
      Alias29.U2752.VerifyChains.Fold.table, getD_zero_replicate, ite_self]
  change stepL l n i.val c (stop l) (List.replicate c 0) 0 = q_end l n i j
  rw [stepL, if_neg folded, zeroPair]
  unfold wireFold wireCircuit q_end Alias29.U2752.ChainDigit.Address.query
  apply oneBlock
  intro w hw
  interval_cases w <;> first
    | rfl
    | simp [c, packHdr0, hiMaskOf, nodeHiBit, nodesPayloadWord, nodeLo0, nodeLo1,
        Alias29.U2752.ChainDigit.Address.words, Alias29.U2752.ChainDigit.Address.low,
        Alias29.U2752.ChainDigit.high] <;> ac_rfl

theorem endpoint_zero_occurs (sk : SecretKey) (l n : ℕ)
    (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3) :
    q_end l n i j ∈ queryList (fun _ => 0) (allTrees sk) := by
  let c := 18 + l % 2 + j.val
  have jlt := j.isLt
  have hf : i.val < htN l := by
    have hi := i.isLt
    interval_cases l <;> exact hi
  have hc : c < chainsL l := by
    interval_cases l <;> norm_num [c, chainsL, plainL] <;> omega
  have pos : 0 < stop l := by unfold stop; split <;> omega
  have step : stop l < widthL l c - 1 := by
    interval_cases l <;> simp [stop, widthL, c] <;> omega
  rw [← zero_step_eq_endpoint l n i j]
  exact allTrees_step_zero_mem sk l n i.val c (stop l) hl hn hf hc pos step

theorem terminal_placed_of_zero_occurs (sk : SecretKey) (l n : ℕ)
    (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3)
    (y : Hash) (q : Query)
    (zeroSeen : q_end l n i j ∈ queryList (fun _ => 0) (allTrees sk))
    (seen : q ∈ queryList ((allSched sk).placeUpTo (allSched sk).n y) (allTrees sk))
    (tag : cls q = some (endpointClass l n i j)) :
    (allSched sk).placeUpTo (allSched sk).n y q = y (q_end l n i j) := by
  obtain ⟨_,canonical⟩ := (allSched_zero_occurs_iff sk (cls_endpoint l n hl hn i j)).mp zeroSeen
  obtain ⟨bound,physical⟩ := allSched_occurrence sk _ seen tag
  rw [← physical, all_placed sk y _ bound, canonical]

theorem terminal_placed (sk : SecretKey) (l n : ℕ)
    (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3)
    (y : Hash) (q : Query)
    (seen : q ∈ queryList ((allSched sk).placeUpTo (allSched sk).n y) (allTrees sk))
    (tag : cls q = some (endpointClass l n i j)) :
    (allSched sk).placeUpTo (allSched sk).n y q = y (q_end l n i j) :=
  terminal_placed_of_zero_occurs sk l n hl hn i j y q
    (endpoint_zero_occurs sk l n hl hn i j) seen tag

theorem undo_placed_read_off_coefficients {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) (q : ↥D) (off : ∀ a, request (seed128 0) a ≠ q.val) :
    (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb q.val = H q.val := by
  let u := Uniform2752.Reader.PM.UpperWalk.undo raw H D
  change u.placed hb q.val = H q.val
  cases tag : cls q.val with
  | none =>
    rw [placed_eq_reference_of_unclassified u hb tag,reference_off_requests u hb q off]
    change (some (H (Uniform2752.Reader.PM.UpperWalk.unmove raw H q.val))).getD 0 = H q.val
    simp only [Uniform2752.Reader.PM.UpperWalk.unmove,tag,Option.getD_some]
  | some k => exact Uniform2752.Reader.PM.UpperWalk.undoPlaced raw H hb q.val k tag

private theorem undo_placed_outside {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) {q : Query} (outside : q ∉ D) :
    (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb q = 0 := by
  let u := Uniform2752.Reader.PM.UpperWalk.undo raw H D
  have off : cls q = none := by
    cases tag : cls q with
    | none => rfl
    | some k =>
      exact (outside (hb (Uniform2752.Reader.PM.UpperWalk.bank
        (Uniform2752.Reader.PM.UpperWalk.step tag)))).elim
  change u.placed hb q = 0
  rw [placed_eq_reference_of_unclassified u hb off,u.reference_eq_extend hb]
  simp only [extend,dif_neg outside]

theorem undo_placed_eq_reinstall {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) :
    (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb =
      extend D ∅ (install (seed128 0) D (Snapshot.cover hb 0) raw (fun d => H d.val)) := by
  let u := Uniform2752.Reader.PM.UpperWalk.undo raw H D
  funext q
  change u.placed hb q =
    extend D ∅ (install (seed128 0) D (Snapshot.cover hb 0) raw (fun d => H d.val)) q
  by_cases inside : q ∈ D
  · by_cases coefficient : ∃ a, request (seed128 0) a = q
    · obtain ⟨a,rfl⟩ := coefficient
      rw [Uniform2752.Reader.PM.UpperWalk.placedAt u hb a,
        Uniform2752.Reader.PM.UpperWalk.rawAt,extend,dif_pos inside]
      change scatter raw a =
        install (seed128 0) D (Snapshot.cover hb 0) raw (fun d => H d.val)
          (select (seed128 0) D (Snapshot.cover hb 0) a)
      exact (Uniform2754.Calls.Fair.fill_at _ _ _ a).symm
    · have off (a : Address) : request (seed128 0) a ≠ q := fun eq => coefficient ⟨a,eq⟩
      rw [extend,dif_pos inside,untouched _ _ _ _ _ _ off]
      exact undo_placed_read_off_coefficients raw H hb ⟨q,inside⟩ off
  · rw [extend,dif_neg inside]
    exact undo_placed_outside raw H hb inside

theorem undo_placed_eq_installed {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) (coefficient : CoeffAt 0 raw H)
    (outside : ∀ q ∉ D, H q = 0) :
    (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb = H := by
  let u := Uniform2752.Reader.PM.UpperWalk.undo raw H D
  funext q
  change u.placed hb q = H q
  by_cases inside : q ∈ D
  · by_cases on : ∃ a, request (seed128 0) a = q
    · obtain ⟨a,rfl⟩ := on
      rw [Uniform2752.Reader.PM.UpperWalk.placedAt u hb a,
        Uniform2752.Reader.PM.UpperWalk.rawAt,coefficient a]
    · exact undo_placed_read_off_coefficients raw H hb ⟨q,inside⟩
        (fun a eq => on ⟨a,eq⟩)
  · exact (undo_placed_outside raw H hb inside).trans (outside q inside).symm

theorem undo_placed_mixed_eq {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) :
    mixed raw ((Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb) = mixed raw H := by
  funext q
  cases tag : cls q with
  | none => simp [mixed,Uniform2752.Reader.PM.UpperWalk.mix,tag]
  | some k =>
    simpa [mixed,Uniform2752.Reader.PM.UpperWalk.mix,tag] using
      Uniform2752.Reader.PM.UpperWalk.undoPlaced raw H hb q k tag

theorem undo_placed_normalized_top {D : Finset Query} (raw : RawTable) (H : Hash)
    (hb : bankBook ⊆ D) :
    let placed := (Uniform2752.Reader.PM.UpperWalk.undo raw H D).placed hb
    normalized raw placed = normalized raw H ∧ keptScan raw placed = keptScan raw H := by
  intro placed
  refine extra_scan_fixed (r := raw) (h := placed) (g := H)
    (fun q _ => congrFun (undo_placed_mixed_eq raw H hb) q) ?_
  intro q seen
  have tree := (treeList (scan raw placed) placed (_root_.Alias29.U2752.Top.scan_queries scanTags _) q seen).1
  have inside := hb (_root_.Alias29.U2754.Images.Bank.included (class_cell (Or.inr tree)).1)
  refine undo_placed_read_off_coefficients raw H hb ⟨q,inside⟩ ?_
  intro b eq
  rw [← eq,request_kind] at tree
  simp [treeKind] at tree

theorem trueReply_eq_iff_retained_eq {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (k : ℕ) (bound : k < total)
    (d : ↥D) (address : d.val = (allSched 0).tp k (u.placed hb)) :
    u.reference hb d.val = u.placed hb d.val ↔
      (u.retained d).getD 0 = u.reference hb ((allSched 0).d0 k) := by
  have tag : cls d.val = some k := by
    rw [address,← allSched_cls]
    exact (allSched 0).htp k bound (u.placed hb)
  have reference : u.reference hb d.val = u.posteriorOrdinary d := by
    apply u.reference_off_requests hb d
    intro b equal
    have off : cls (request (seed128 0) b) = none :=
      cls_prfL false b.1.1.val b.1.2.1.val b.1.2.2.val b.2.val (seed128 0)
    rw [equal,tag] at off
    cases off
  have physical : u.placed hb d.val = u.reference hb ((allSched 0).d0 k) := by
    rw [address]
    exact all_placed 0 (u.reference hb) k bound
  rw [reference,physical] <;> rfl

theorem trueReply_ne_of_omitted {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (k : ℕ) (bound : k < total)
    (d : ↥D) (address : d.val = (allSched 0).tp k (u.placed hb))
    (omitted : u.retained d = none)
    (nonzero : u.reference hb ((allSched 0).d0 k) ≠ 0) :
    u.reference hb d.val ≠ u.placed hb d.val := by
  intro same
  have word := (trueReply_eq_iff_retained_eq u hb k bound d address).mp same
  exact nonzero (by simpa only [omitted,Option.getD_none] using word.symm)

theorem placed_mixed_walk_of_trueReplies {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (H : Hash)
    (words : ∀ k < total, H ((allSched 0).tp k (u.placed hb)) =
      u.placed hb ((allSched 0).tp k (u.placed hb))) :
    queryList (u.placed hb) (allTrees 0) = queryList (mixed u.raw H) (allTrees 0) := by
  apply Uniform2752.Reader.PM.UpperWalk.onList
  intro q seen
  rcases Uniform2752.Reader.PM.UpperWalk.listed _ (Uniform2752.Reader.PM.UpperWalk.allowed 0) (u.placed hb) q seen with
    ⟨k,tag⟩ | ⟨addr,rfl⟩
  · obtain ⟨bound,eq⟩ := allSched_occurrence 0 (u.placed hb) seen tag
    rw [mixed,Uniform2752.Reader.PM.UpperWalk.mix,tag]
    change u.placed hb q = H q
    rw [← eq]
    exact (words k bound).symm
  · have off : cls (request (seed128 0) addr) = none :=
      cls_prfL false addr.1.1.val addr.1.2.1.val addr.1.2.2.val addr.2.val (seed128 0)
    simpa only [mixed,Uniform2752.Reader.PM.UpperWalk.mix,off,Option.isSome_none,Bool.false_eq_true,if_false]
      using Uniform2752.Reader.PM.UpperWalk.placedAt u hb addr

theorem placed_mixed_walk {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) :
    queryList (u.placed hb) (allTrees 0) =
      queryList (mixed u.raw (u.placed hb)) (allTrees 0) :=
  placed_mixed_walk_of_trueReplies u hb (u.placed hb) (fun _ _ => rfl)

theorem packet_eq_undo_of_trueReplies {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (H : Hash)
    (words : ∀ k < total, H ((allSched 0).tp k (u.placed hb)) =
      u.placed hb ((allSched 0).tp k (u.placed hb))) :
    u.packet hb = (Uniform2752.Reader.PM.UpperWalk.undo u.raw H D).packet hb := by
  rw [SignedRow.AllRow.undoPacket]
  funext q
  unfold Snapshot.packet Uniform2752.Reader.PM.UpperWalk.packet
  cases cls q with
  | none => rfl
  | some k =>
    change (allSched 0).tp k (u.placed hb) = (allSched 0).tp k (mixed u.raw H)
    rw [allSched_tp,allSched_tp]
    unfold Uniform2752.Reader.Program.kth
    rw [placed_mixed_walk_of_trueReplies u hb H words]

theorem placed_eq_reference_of_unclassified {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) {q : Query} (off : cls q = none) :
    u.placed hb q = u.reference hb q := by
  rw [Snapshot.placed,(allSched 0).placed_off]
  intro k _ hit
  rw [allSched_cls,off] at hit
  cases hit

theorem placed_eq_reference_of_direct {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) {q : Query} (direct : DirectGate.Direct q) :
    u.placed hb q = u.reference hb q :=
  placed_eq_reference_of_unclassified u hb direct.2.2

theorem placed_eq_reference_of_other_byte {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) {q : Query}
    (zero : q.2.toNat % 256 ≠ 0) (four : q.2.toNat % 256 ≠ 4) :
    u.placed hb q = u.reference hb q := by
  apply placed_eq_reference_of_unclassified u hb
  apply cls_none
  intro l t lf c st kind
  have step : chainKind (classifyQuery q) := by rw [kind]; exact True.intro
  rcases (class_cell (Or.inl step)).2 with low | low
  · exact zero low.1
  · exact four low.1

theorem undo_trueReplies_distinguished {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (H : Hash)
    (words : ∀ k < total, H ((allSched 0).tp k (u.placed hb)) =
      u.placed hb ((allSched 0).tp k (u.placed hb))) (k : ℕ) (bound : k < total) :
    (Uniform2752.Reader.PM.UpperWalk.undo u.raw H D).reference hb
        ((allSched 0).d0 k) = u.reference hb ((allSched 0).d0 k) := by
  have same : (allSched 0).tp k (mixed u.raw H) = (allSched 0).tp k (u.placed hb) := by
    rw [allSched_tp,allSched_tp]
    unfold Uniform2752.Reader.Program.kth
    rw [placed_mixed_walk_of_trueReplies u hb H words]
  calc
    _ = H ((allSched 0).tp k (mixed u.raw H)) :=
      Uniform2752.Reader.PM.UpperWalk.distinguishedAt u.raw H hb k bound
    _ = H ((allSched 0).tp k (u.placed hb)) := congrArg H same
    _ = u.placed hb ((allSched 0).tp k (u.placed hb)) := words k bound
    _ = u.reference hb ((allSched 0).d0 k) := all_placed 0 (u.reference hb) k bound

theorem undo_placed_distinguished {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (k : ℕ) (bound : k < total) :
    (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.placed hb) D).reference hb
        ((allSched 0).d0 k) = u.reference hb ((allSched 0).d0 k) :=
  undo_trueReplies_distinguished u hb (u.placed hb) (fun _ _ => rfl) k bound

theorem undo_trueReplies_endpoint {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (H : Hash)
    (words : ∀ k < total, H ((allSched 0).tp k (u.placed hb)) =
      u.placed hb ((allSched 0).tp k (u.placed hb))) (l n : ℕ)
    (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3) :
    (Uniform2752.Reader.PM.UpperWalk.undo u.raw H D).reference hb
        (q_end l n i j) = u.reference hb (q_end l n i j) := by
  obtain ⟨bound,canonical⟩ := (allSched_zero_occurs_iff 0 (cls_endpoint l n hl hn i j)).mp
    (endpoint_zero_occurs 0 l n hl hn i j)
  rw [← canonical]
  exact undo_trueReplies_distinguished u hb H words _ bound

theorem undo_placed_endpoint {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D) (l n : ℕ)
    (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3) :
    (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.placed hb) D).reference hb
        (q_end l n i j) = u.reference hb (q_end l n i j) :=
  undo_trueReplies_endpoint u hb (u.placed hb) (fun _ _ => rfl) l n hl hn i j

theorem scheduled_terminal_of_placed {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) {physical : Hash}
    (sch : Scheduled u.raw (u.placed hb) physical)
    (l n : ℕ) (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3)
    {q : Query} (seen : q ∈ queryList (mixed u.raw (u.placed hb)) (allTrees 0))
    (tag : cls q = some (endpointClass l n i j)) :
    physical q = u.reference hb (q_end l n i j) := by
  have onPlaced : q ∈ queryList (u.placed hb) (allTrees 0) := by
    rwa [placed_mixed_walk u hb]
  exact (sch q seen _ tag).trans
    (terminal_placed 0 l n hl hn i j (u.reference hb) q onPlaced tag)

theorem scheduled_terminal_of_undo {D : Finset Query} (hb : bankBook ⊆ D)
    {raw : RawTable} {H physical : Hash} (sch : Scheduled raw H physical)
    (l n : ℕ) (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3)
    {q : Query} (seen : q ∈ queryList (mixed raw H) (allTrees 0))
    (tag : cls q = some (endpointClass l n i j)) :
    physical q = (Uniform2752.Reader.PM.UpperWalk.undo raw H D).reference hb (q_end l n i j) := by
  let u := Uniform2752.Reader.PM.UpperWalk.undo raw H D
  have onPlaced : q ∈ queryList (u.placed hb) (allTrees 0) := by
    rw [Uniform2752.Reader.PM.UpperWalk.sameWalk]
    exact seen
  calc
    physical q = H q := sch q seen _ tag
    _ = u.placed hb q := (Uniform2752.Reader.PM.UpperWalk.undoPlaced raw H hb q _ tag).symm
    _ = u.reference hb (q_end l n i j) :=
      terminal_placed 0 l n hl hn i j (u.reference hb) q onPlaced tag

theorem shift_endpoint_eq_reference (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    (l n : ℕ) (hl : l < 4) (i : Fin (leaves l)) (j : Fin 3) :
    shift a Q s u.posteriorOrdinary (endpoint (bank a Q) l n i j) =
      u.reference (bank a Q) (q_end l n i j) := by
  let q := endpoint (bank a Q) l n i j
  have kind : classifyQuery q.val =
      .wotsChain l (n % 2^64) (i.val % 4096) ((18 + l % 2 + j.val) % 32) (stop l) := by
    change classifyQuery (q_end l n i j) = _
    unfold q_end
    exact classify_chain _ (stop l) 0 hl (by unfold stop; split <;> omega)
  have g : q.val ∈ G2752 := by simp [G2752, kind, inG]
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q.val := by
    rintro ⟨r,⟨⟨p,fit⟩,_,_⟩,eq⟩
    have no := hG _ g
    rw [← eq, ringRowAt r fit.1] at no
    cases no
  change phiShift (domain a Q) (quarter_book (bank a Q)) s u.posteriorOrdinary q =
    u.reference (bank a Q) q.val
  rw [phiShift_off_quarter _ _ _ _ _ off]
  symm
  apply u.reference_off_requests (bank a Q) q
  intro z eq
  have impossible := congrArg classifyQuery eq
  rw [request_kind, kind] at impossible
  cases impossible

theorem tau_shift_eq_reference (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    (l n : ℕ) (hl : l < 4) :
    tau (bank a Q) l n (shift a Q s u.posteriorOrdinary) =
      fun i j => project (u.reference (bank a Q) (q_end l n i j)) := by
  funext i j
  exact congrArg project (shift_endpoint_eq_reference a Q u s l n hl i j)

theorem taggedLeaf_of_reference_endpoints (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    {l : Layer} (n : ℕ) {H : Hash} {o b v : MachineState}
    (lead : Alias29.U2752.LowerFrames.Leaf l (resultPC l) o b)
    (built : Alias29.U2752.SignerLog.Leaf.Built l H b v)
    (reads : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      threeWords (fun k => v.getMem (source i.val k)) j.val =
        (project (u.reference (bank a Q) (q_end (layerNumber l).val n i j))).val) :
    TaggedLeaf H l o (tau (bank a Q) (layerNumber l).val n (shift a Q s u.posteriorOrdinary)) := by
  rw [tau_shift_eq_reference a Q u s _ n ((layerNumber l).isLt.trans (by decide))]
  exact ⟨b,v,lead,built,reads⟩

namespace PhysicalTerminal

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Builder EndRead)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay
  (reference leafFacts reference_last_packet)
open _root_.Alias29.U2752.LowerLeaf (seedWords rounds plain chains)
open _root_.Alias29.U2752.LeafMark (endpointAddr)

private theorem source_triple (l : Layer) (j r : Fin 3) :
    _root_.Alias29.U2752.LowerLeaf.source l (3*j.val+r.val) =
      endpointAddr (plain l+6+j.val) + BitVec.ofNat 64 (8*r.val) := by
  cases l <;> fin_cases j <;> fin_cases r <;> decide

private theorem endRead_nat {v : MachineState} {d : ℕ} {X : Node} (read : EndRead v d X) :
    (v.getMem (endpointAddr d)).toNat + 2^64 * (v.getMem (endpointAddr d + 8)).toNat +
      2^128 * (v.getMem (endpointAddr d + 16)).toNat = X.toNat := by
  have hi : (v.getMem (endpointAddr d + 16)).toNat = X.toNat / 2^128 := by
    rw [read.high, _root_.Alias29.U2752.PairWrite.high, BitVec.getLsbD, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have top : X.toNat / 2^128 < 2 := by have := X.isLt; omega
    rcases (show X.toNat / 2^128 = 0 ∨ X.toNat / 2^128 = 1 by omega) with e | e <;>
      rw [e] <;> rfl
  rw [read.low, read.middle, hi]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  have div : X.toNat / 2^64 / 2^64 = X.toNat / 2^128 := by
    rw [Nat.div_div_eq_div_mul] <;> rfl
  rw [← div]
  omega

private theorem chainNodeOf_nat (w : BitVec 256) : (chainNodeOf w).toNat = (project w).val := by
  have a := Nat.mod_lt w.toNat (by decide : 0 < 2^121)
  have b := Nat.mod_lt (w.toNat / 2^128 % 2^64) (by decide : 0 < 131)
  have h : w.toNat % 2^121 + w.toNat / 2^128 % 2^64 % 131 * 2^121 < 2^129 := by omega
  simp only [chainNodeOf, project, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h]
  omega

theorem stored_endpoint_packet {l : Layer} {H physical : Hash} {o v : MachineState}
    {qs : List Query} {raw : RawTable} {sk : SecretKey}
    (build : Builder physical l o v qs) (seed : seedWords o = seed128 sk)
    (co : CoeffAt sk raw physical) (sch : Scheduled raw H physical)
    (bound : (o.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (i : Fin (leaves (layerNumber l).val)) (j : Fin 3) :
    ∃ q, q ∈ queryList (mixed raw H) (allTrees 0) ∧
      cls q = some (endpointClass (layerNumber l).val (o.getReg .x11).toNat i j) ∧
      threeWords (fun k => v.getMem (source i.val k)) j.val = (project (H q)).val := by
  have hf : i.val < _root_.Alias29.U2752.LogHeap.Logical.leaves l := by
    cases l <;> exact i.isLt
  let d := plain l+6+j.val
  have hd : d < chains l := by
    unfold d chains
    have := j.isLt
    omega
  obtain ⟨_,_,leaf,word⟩ := build.sourceResult hf
  rw [seed] at leaf
  obtain ⟨z,disp,read⟩ := leafFacts co sch bound hf leaf
  let X := ((reference raw H l (o.getReg .x11) i.val).getD d []).getLastD 0
  have endRead : EndRead z d X := (read d hd).1
  have saved (r : Fin 3) :
      v.getMem (source i.val (3*j.val+r.val)) =
        z.getMem (endpointAddr d + BitVec.ofNat 64 (8*r.val)) := by
    have hk : 3*j.val+r.val < 9 := by have := j.isLt; have := r.isLt; omega
    rw [word _ hk, disp.output.words _ hk, source_triple]
  have w₀ : v.getMem (source i.val (3*j.val)) = z.getMem (endpointAddr d) := by
    simpa only [Nat.add_zero, BitVec.add_zero] using saved (0 : Fin 3)
  have w₁ : v.getMem (source i.val (3*j.val+1)) = z.getMem (endpointAddr d+8) := saved 1
  have w₂ : v.getMem (source i.val (3*j.val+2)) = z.getMem (endpointAddr d+16) := saved 2
  have triple : threeWords (fun k => v.getMem (source i.val k)) j.val = X.toNat := by
    rw [threeWords, w₀, w₁, w₂]
    exact endRead_nat endRead
  obtain ⟨q,seen,tag,node⟩ := reference_last_packet raw H bound hf hd
  have lEq : LowerLeaf.layer l = (layerNumber l).val := by cases l <;> rfl
  have dEq : d = 18 + (layerNumber l).val % 2 + j.val := by cases l <;> rfl
  have stEq : rounds l - 1 = stop (layerNumber l).val := by cases l <;> rfl
  have clsQ : cls q = some (endpointClass (layerNumber l).val (o.getReg .x11).toNat i j) := by
    simpa only [endpointClass, lEq, dEq, stEq] using tag
  have keep : mixed raw H q = H q := by
    rw [mixed, Uniform2752.Reader.PM.UpperWalk.mix, clsQ] <;> rfl
  change X = chainNodeOf (mixed raw H q) at node
  exact ⟨q,seen,clsQ,by rw [triple, node, keep, chainNodeOf_nat]⟩

theorem stored_endpoint_of_scheduled {D : Finset Query} (hb : bankBook ⊆ D)
    {l : Layer} {H physical : Hash} {o v : MachineState}
    {qs : List Query} {raw : RawTable} {sk : SecretKey}
    (build : Builder physical l o v qs) (seed : seedWords o = seed128 sk)
    (co : CoeffAt sk raw physical) (sch : Scheduled raw H physical)
    (bound : (o.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (i : Fin (leaves (layerNumber l).val)) (j : Fin 3) :
    threeWords (fun k => v.getMem (source i.val k)) j.val =
      (project ((Uniform2752.Reader.PM.UpperWalk.undo raw H D).reference hb
        (q_end (layerNumber l).val (o.getReg .x11).toNat i j))).val := by
  obtain ⟨q,seen,tag,stored⟩ := stored_endpoint_packet build seed co sch bound i j
  have nBound : (o.getReg .x11).toNat < treesL (layerNumber l).val := by
    cases l <;> exact bound
  have reply := scheduled_terminal_of_undo hb sch _ _ ((layerNumber l).isLt.trans (by decide))
    nBound i j seen tag
  rw [stored, ← sch q seen _ tag, reply]

theorem taggedLeaf_of_builder (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    {l : Layer} {H physical : Hash} {o v : MachineState}
    {qs : List Query} {raw : RawTable} {sk : SecretKey}
    (build : Builder physical l o v qs) (seed : seedWords o = seed128 sk)
    (co : CoeffAt sk raw physical) (sch : Scheduled raw H physical)
    (bound : (o.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (same : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (o.getReg .x11).toNat i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q) :
    TaggedLeaf physical l o (tau (bank a Q) (layerNumber l).val (o.getReg .x11).toNat
      (shift a Q s u.posteriorOrdinary)) := by
  obtain ⟨b,lead,built⟩ := build.cut
  apply taggedLeaf_of_reference_endpoints a Q u s _ lead built
  intro i j
  rw [stored_endpoint_of_scheduled (bank a Q) build seed co sch bound i j, same i j]

end PhysicalTerminal

private theorem paidCell_off_quarter {D : Finset Query} {p : Place} {l : Layer}
    (j : PaidCell D p l) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = j.val.val := by
  rintro ⟨r,⟨⟨p',fit⟩,_,_⟩,eq⟩
  have row := j.property
  change row2752 j.val.val = some (addr (index (layerNumber l)).val p) at row
  rw [← eq, ringRowAt r fit.1] at row
  have impossible := Option.some.inj row
  cases l <;> cases impossible

theorem shift_paidCell_eq_reference (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    {p : Place} {l : Layer} (j : PaidCell (domain a Q) p l) :
    shift a Q s u.posteriorOrdinary j.val = u.reference (bank a Q) j.val.val := by
  change phiShift (domain a Q) (quarter_book (bank a Q)) s u.posteriorOrdinary j.val = _
  rw [phiShift_off_quarter _ _ _ _ _ (paidCell_off_quarter j)]
  exact (u.reference_on_row (bank a Q) j.val j.property).symm

theorem matches_paid_shift_iff (a : Adversary signSub.sizes) (Q : ℕ)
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

theorem paidCell_direct {D : Finset Query} {p : Place} {l : Layer}
    (j : PaidCell D p l) : DirectGate.Direct j.val.val := by
  have one : j.val.val.1 = 0 := by
    by_contra long
    have noOffer : offerOf j.val.val = none := by
      unfold offerOf
      split <;> simp [long]
    have noRow : row2752 j.val.val = none := by
      unfold row2752 classifyQuery
      split <;> simp [long,kindRow,htOfKind,offerAddr2752,noOffer,placeOf]
    have someRow := j.property
    change row2752 j.val.val = some (addr (index (layerNumber l)).val p) at someRow
    rw [noRow] at someRow
    cases someRow
  apply paidRow_direct (p := p) (l := l)
  refine ⟨one,?_⟩
  cases l <;> exact j.property

theorem topCell_direct {D : Finset Query} (j : J_HT3 D) :
    DirectGate.Direct j.val.val := by
  have kind := j.property
  have tree : treeKind (classifyQuery j.val.val) := by
    generalize e : classifyQuery j.val.val = k at kind ⊢
    cases k <;> simp_all [topPacket, treeKind]
  obtain ⟨mode,low⟩ := class_cell (.inr tree)
  have noChain : cls j.val.val = none := cls_none _ (fun _ _ _ _ _ e => by
    simp [e, treeKind] at tree)
  exact ⟨mode,low.elim (fun h => .inl h.1) (fun h => .inr h.1),noChain⟩

theorem shift_topCell_eq_reference (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    (j : J_HT3 (domain a Q)) :
    shift a Q s u.posteriorOrdinary j.val = u.reference (bank a Q) j.val.val := by
  have direct := topCell_direct j
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = j.val.val := by
    rintro ⟨r,_,eq⟩
    have low := direct.2.1
    rw [← eq] at low
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
    omega
  change phiShift (domain a Q) (quarter_book (bank a Q)) s u.posteriorOrdinary j.val = _
  rw [phiShift_off_quarter _ _ _ _ _ off]
  symm
  apply u.reference_off_requests (bank a Q) j.val
  intro z eq
  have low := direct.2.1
  rw [← eq, request_low] at low
  omega

theorem matches_paid_shift_of_fitted (a : Adversary signSub.sizes) (Q : ℕ)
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

theorem paid_record_of_search_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w before caller out : MachineState} {l : Layer}
    (launch : Launch x d w)
    (search : Search x d w l (input x l) before caller out) (one : out.getReg .x10 = 1)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (c : Fin (newCT (layerNumber l).succ.val)) (target : readTarget caller = c.val)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q) :
    let tag := tau (bank a Q) (layerNumber l).val (treeNumber x.p l)
      (shift a Q seed u.posteriorOrdinary)
    ∃ qs b,
      paidHit (D := domain a Q) x.p l tag c (seenMap (domain a Q) x.p l x.h qs) b ∧
      Cylinders.matchesBlock (seenMap (domain a Q) x.p l x.h qs)
        (fun j => shift a Q seed u.posteriorOrdinary j.val) ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        (result x l).2.2 = (b i).val % newCT (layerNumber l).val := by
  intro tag
  obtain ⟨skEq,treeEq,treeBound⟩ := (search.actualStage one).builderInputs
  obtain ⟨v,bs,_,build,_⟩ := search.entry.commonBuild launch x.h
  have tagged : TaggedLeaf x.h l caller tag := by
    have physical := PhysicalTerminal.taggedLeaf_of_builder a Q u seed build skEq coeff sch
      (by rw [treeEq]; exact treeBound)
      (fun i j => by simpa only [treeEq] using endpoints i j)
    simpa only [tag, treeEq] using physical
  obtain ⟨_,handed⟩ := search.carry (search.tag.mpr one)
  obtain ⟨_,tree,_⟩ := handed.tree
  obtain ⟨qs,b,trace,record,outgoing⟩ :=
    paid_record_with_rows (bank a Q) x.p l tag c launch search.entry rfl target tagged tree.pc
  refine ⟨qs,b,record,?_,?_⟩
  · apply (matches_paid_shift_iff a Q u seed x.p l x.h qs).mpr
    intro j seen
    exact (direct _ (paidRow_direct (trace j.val.val seen))).symm
  · intro i hi
    exact handed.step.1.symm.trans (outgoing i hi)

theorem paid_record_of_fitted_search (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w before caller out : MachineState} {l : Layer}
    (launch : Launch x d w)
    (search : Search x d w l (input x l) before caller out) (one : out.getReg .x10 = 1)
    (sameHash : x.h = trial.h) (coeff : CoeffAt x.sk src.raw x.h)
    (sch : Scheduled src.raw src.hash x.h)
    (c : Fin (newCT (layerNumber l).succ.val)) (target : readTarget caller = c.val)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q) :
    let tag := tau (bank a Q) (layerNumber l).val (treeNumber x.p l)
      (shift a Q seed u.posteriorOrdinary)
    ∃ qs b,
      paidHit (D := domain a Q) x.p l tag c (seenMap (domain a Q) x.p l x.h qs) b ∧
      Cylinders.matchesBlock (seenMap (domain a Q) x.p l x.h qs)
        (fun j => shift a Q seed u.posteriorOrdinary j.val) ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        (result x l).2.2 = (b i).val % newCT (layerNumber l).val := by
  have direct (q : Query) (hq : DirectGate.Direct q) : x.h q = u.reference (bank a Q) q := by
    rw [sameHash,← ref]
    obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
    exact DirectGate.read attached keep (bank a Q)
      (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) hq
  exact paid_record_of_search_of_direct a Q u seed launch search one coeff sch direct c target endpoints

theorem fitted_entry_success_of_matched (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w before caller : MachineState} {p : Place} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y before caller)
    (sameRow : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {c : Fin (newCT (layerNumber l).succ.val)} (target : readTarget caller = c.val)
    {r : PaidCell (domain a Q) p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l
      (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) (shift a Q seed u.posteriorOrdinary))
      c r b)
    (matchedBlock : Cylinders.matchesBlock r (fun j => shift a Q seed u.posteriorOrdinary j.val)) :
    (treeRun x.h before l).1.pc = successPC l ∧
    ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
      readTarget (treeRun x.h before l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨skEq,treeEq,treeBound⟩ := entry.builderInputs
  obtain ⟨v,qs,_,build,_⟩ := entry.commonBuild launch x.h
  have tagged := PhysicalTerminal.taggedLeaf_of_builder a Q u seed build skEq coeff sch
    (by rw [treeEq]; exact treeBound)
    (fun i j => by simpa only [treeEq] using endpoints i j)
  rw [treeEq] at tagged
  refine record.entry_success_of_match (bank a Q) launch entry sameRow target tagged ?_
  intro j value reply
  obtain ⟨q,paid⟩ := record.reply_paidRow reply
  exact (direct _ (paidRow_direct paid)).trans
    ((shift_paidCell_eq_reference a Q u seed j).symm.trans (matchedBlock j value reply))

theorem fitted_entry_record_of_noMiss (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w before caller : MachineState} {p : Place} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y before caller)
    (sameRow : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)
    {c : Fin (newCT (layerNumber l).succ.val)} (target : readTarget caller = c.val)
    (noMiss : ¬ paidVisit p l
      (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) (shift a Q seed u.posteriorOrdinary))
      c (fun j => shift a Q seed u.posteriorOrdinary j.val)) :
    let tag := tau (bank a Q) (layerNumber l).val (treeNumber x.p l)
      (shift a Q seed u.posteriorOrdinary)
    ∃ (r : PaidCell (domain a Q) p l → Option Ans) (b : Opp (layerNumber l).val),
      paidHit p l tag c r b ∧
      Cylinders.matchesBlock r (fun j => shift a Q seed u.posteriorOrdinary j.val) ∧
      (treeRun x.h before l).1.pc = successPC l ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h before l).1 = (b i).val % newCT (layerNumber l).val := by
  intro tag
  obtain ⟨skEq,treeEq,treeBound⟩ := entry.builderInputs
  obtain ⟨v,qs,_,build,_⟩ := entry.commonBuild launch x.h
  have tagged := PhysicalTerminal.taggedLeaf_of_builder a Q u seed build skEq coeff sch
    (by rw [treeEq]; exact treeBound)
    (fun i j => by simpa only [treeEq] using endpoints i j)
  rw [treeEq] at tagged
  have all : fullBlock (fun j : PaidCell (domain a Q) p l =>
      shift a Q seed u.posteriorOrdinary j.val) x.h :=
    fun j => (shift_paidCell_eq_reference a Q u seed j).trans (direct _ (paidCell_direct j)).symm
  have win : (treeRun x.h before l).1.pc = successPC l := by
    by_contra miss
    exact noMiss ⟨x,d,w,before,caller,y,launch,entry,all,sameRow,target,tagged,miss⟩
  obtain ⟨qs,b,_,record,out⟩ :=
    paid_record_with_rows (bank a Q) p l tag c launch entry sameRow target tagged win
  exact ⟨_,b,record,(matches_seenMap _ _ _).2 (fun j _ => all j),win,out⟩

theorem clean_pair_reference {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : bankBook ⊆ D) :
    normalized u.raw (extend D ∅ (cleanTab u.posteriorOrdinary)) =
      normalized u.raw (u.reference hb) := by
  rw [SignedRow.clean_normalized, u.reference_eq_extend hb]
  exact (normalized_install (seed128 0) (Snapshot.cover hb 0) u.raw u.posteriorOrdinary).symm

theorem source_pair_carry (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (menu : Menu Supplier.Var) :
    carryOfTop u.raw u.posteriorOrdinary = fun s _ _ _ _ =>
      ⟨markForLeaf (posteriorSourceWith a Q input u payload owner menu).pair s.2.2.2.val,
        _root_.Alias29.U2752.Top.token_lt _⟩ := by
  rw [carryOfTop_eq_pair, u.clean_pair_reference (bank a Q)] <;> rfl

#print axioms paidCell_direct
#print axioms fitted_entry_success_of_matched
#print axioms fitted_entry_record_of_noMiss
#print axioms normalized_install
#print axioms source_pair_carry
#print axioms terminal_placed
#print axioms placed_eq_reference_of_direct
#print axioms placed_eq_reference_of_other_byte
#print axioms undo_placed_read_off_coefficients
#print axioms undo_placed_eq_reinstall
#print axioms undo_placed_eq_installed
#print axioms undo_placed_mixed_eq
#print axioms undo_placed_normalized_top
#print axioms trueReply_eq_iff_retained_eq
#print axioms trueReply_ne_of_omitted
#print axioms packet_eq_undo_of_trueReplies
#print axioms undo_trueReplies_endpoint
#print axioms undo_placed_endpoint
#print axioms scheduled_terminal_of_placed
#print axioms scheduled_terminal_of_undo
#print axioms taggedLeaf_of_reference_endpoints
#print axioms PhysicalTerminal.taggedLeaf_of_builder
#print axioms matches_paid_shift_iff
#print axioms paid_record_of_search_of_direct
#print axioms paid_record_of_fitted_search

end
end Uniform2752.Reader.Prep.Measure.Snapshot
