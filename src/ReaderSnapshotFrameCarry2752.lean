import ReaderMeasureSeedFactory2752
import Uniform2752NonceCleanPair
import SignLogInstalledGridBackground2752
import ReaderPaidCylinder2752
import Uniform2752NonceAwayVector
import Uniform2752NonceDirectGate
import SignLogRetainedTopQuery2752
import Uniform2752NonceBuilderSchedule

/-! Compare the actual signing top pair and the cleaned posterior carry. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752 SignerLog Top)
open Alias29.U2752.Coupled (fillFree)
open Alias29.Contest (extend)
open Alias29.Images.Tree (seed128 htN)
open Alias29.U2754.Images (Address Bank RawTable install request untouched)
open Uniform2752.Reader.PlaceLayers
  (cls clsK cls_none cls_prfL idxL treesL treesL_le chainsL widthL plainL allSched
    allSched_occurrence allSched_zero_occurs_iff allTrees all_placed allTrees_step_zero_mem
    pairL stepL)
open Uniform2752.Reader.PlaceTop (classify_prf)
open Uniform2752.Reader.Program (queryList)
open Alias29.U2752.MaskClasses
  (row2752 G2752 inG hG htOfKind kindRow offerAddr2752 placeOf posAddr)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Alias29.U2752.PacketClassifier (classifyQuery classify_chain)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open Alias29.U2752.LogHeap.Logical.Traverse (PaidRow heapPaid)
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TaggedLeaf)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain (oneBlock)
open Alias29.U2752.LogHeap.Logical (source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.Reader.PaidCylinder (PaidCell seenMap matches_seenMap)
open Uniform2752.Reuse.Mask.LogRows
  (Cylinders endpoint leaves project q_end stop storesTri tau threeWords)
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
  (normalized mixed scan scanTags treeList Scheduled)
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

private theorem request_kind (sd : BitVec 128) (z : Address) :
    classifyQuery (request sd z) = .prf :=
  classify_prf false z.1.1.val z.1.2.1.val z.1.2.2.val z.2.val sd

private theorem reference_off_requests {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : Bank.book ⊆ D) (q : ↥D)
    (off : ∀ z, request (seed128 0) z ≠ q.val) :
    u.reference hb q.val = u.posteriorOrdinary q := by
  rw [u.reference_eq_extend hb, extend, dif_pos q.property]
  exact untouched (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary q off

theorem reference_on_row {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) (q : ↥D) {a : Uniform2752.Reuse.Mask.Addr}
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

theorem placed_mixed_walk {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) :
    queryList (u.placed hb) (allTrees 0) =
      queryList (mixed u.raw (u.placed hb)) (allTrees 0) := by
  apply Uniform2752.Reader.PM.UpperWalk.onList
  intro q seen
  rcases Uniform2752.Reader.PM.UpperWalk.listed _ (Uniform2752.Reader.PM.UpperWalk.allowed 0) (u.placed hb) q seen with
    ⟨k,tag⟩ | ⟨addr,rfl⟩
  · rw [mixed, Uniform2752.Reader.PM.UpperWalk.mix, tag] <;> rfl
  · have off : cls (request (seed128 0) addr) = none :=
      cls_prfL false addr.1.1.val addr.1.2.1.val addr.1.2.2.val addr.2.val (seed128 0)
    simpa only [mixed, Uniform2752.Reader.PM.UpperWalk.mix, off, Option.isSome_none, Bool.false_eq_true, if_false]
      using Uniform2752.Reader.PM.UpperWalk.placedAt u hb addr

theorem scheduled_terminal_of_placed {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) {physical : Hash}
    (sch : Scheduled u.raw (u.placed hb) physical)
    (l n : ℕ) (hl : l < 4) (hn : n < treesL l) (i : Fin (leaves l)) (j : Fin 3)
    {q : Query} (seen : q ∈ queryList (mixed u.raw (u.placed hb)) (allTrees 0))
    (tag : cls q = some (endpointClass l n i j)) :
    physical q = u.reference hb (q_end l n i j) := by
  have onPlaced : q ∈ queryList (u.placed hb) (allTrees 0) := by
    rwa [placed_mixed_walk u hb]
  exact (sch q seen _ tag).trans
    (terminal_placed 0 l n hl hn i j (u.reference hb) q onPlaced tag)

theorem scheduled_terminal_of_undo {D : Finset Query} (hb : Bank.book ⊆ D)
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

theorem shift_endpoint_eq_reference (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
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

theorem tau_shift_eq_reference (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (s : SeedWords)
    (l n : ℕ) (hl : l < 4) :
    tau (bank a Q) l n (shift a Q s u.posteriorOrdinary) =
      fun i j => project (u.reference (bank a Q) (q_end l n i j)) := by
  funext i j
  exact congrArg project (shift_endpoint_eq_reference a Q u s l n hl i j)

theorem taggedLeaf_of_reference_endpoints (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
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
#print axioms terminal_placed
#print axioms scheduled_terminal_of_placed
#print axioms scheduled_terminal_of_undo
#print axioms taggedLeaf_of_reference_endpoints
#print axioms matches_paid_shift_iff
#print axioms matches_paid_shift_of_fitted

end
end Uniform2752.Reader.Prep.Measure.Snapshot
