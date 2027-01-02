import ReaderKeptTokens2752
import ReaderSnapshotFrameCarry2752
import ReaderPosteriorFrameSplice2752
import ReaderFocusedOwnerPublic2752

/-! Reduce actual frame readback to the two outcome guards at that frame. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf OracleComp
open Alias29.Images.Tree (seed128)
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Top renaming markFor → markForLeaf
open _root_.Alias29.U2752.Signer.TopTokens renaming mark → tokenMark
open _root_.Alias29.U2754.Images.Bank renaming book → bankBook
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay renaming normalized → normalizedTop

open Alias29.Contest (extend)
open Alias29.Digest (Answer)
open Alias29.U2754.Images (Address request untouched install scatter select)
open Alias29.U2752.PacketClassifier (classifyQuery classify_msg classify_chain)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (chainKind)
open Uniform2752.Digest (pick)
open Uniform2752.Reader.PlaceLayers (allSched total)
open Uniform2752.Digest.Payment (held)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
  (clearAt mem_keep_decisions_iff ownerCarry scanInput tau q_end stop)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (decoded decoded_live_frames observedWords frameLive frameDecoder Payload rowDecisions
    carry_shift shift observedWords_splice rowDecisions_splice frameDecoder_splice frameWords)
open Uniform2752.Reader.ConcreteKernel (msgCoordinates spliceMsg cleanTab cleanTab_spliceMsg)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu msg_low)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier renaming Var → SupplierVar
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (seedEq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg screened)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (installationSeed request_low)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000

namespace FrameDigest

open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Signer
open _root_.Uniform2752.Digest (good layout)
open _root_.Uniform2752.Digest.Fitted (good_iff layout_eq)
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.External
open _root_.Short2755.Primary.RootGame.Alias29.External.Projection (numberOf)
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open _root_.Short2755.Primary.RootGame.CellChoice.Build.KeyTail (strong usable)
open _root_.Alias29.U2754.DigestP (Carry Place)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
  (point2752)

def pairCarry (pair : Node × Node) : Carry point2752 :=
  fun s _ _ _ _ => ⟨_root_.Alias29.U2752.Top.markFor pair s.2.2.2.val,
    _root_.Alias29.U2752.Top.token_lt _⟩

theorem check_iff_pick (pair : Node × Node)
    (m : _root_.Short2755.Primary.RootGame.Alias29.Census.Mask (Fin 512)) (w : BitVec 256) :
    Draw2754P.check point2752 m (pairCarry pair) w.toFin = true ↔
      ∃ s, pick (tokenMark pair) w = some s ∧ s ∈ m.allowed := by
  by_cases h : good w
  · have hb := (good_iff w).mp h
    change _root_.Alias29.U2754.DigestP.good point2752
      (_root_.Alias29.U2754.DigestP.limbs w.toFin) at hb
    simp only [Draw2754P.check, pick, dif_pos h, dif_pos hb, layout_eq,
      decide_eq_true_eq]
    generalize layout (⟨w,h⟩ : _root_.Uniform2752.Digest.Accepted) = v
    rcases v with ⟨⟨s,q,z,r,k,j⟩,t⟩
    change (s ∈ m.allowed ∧ t = tokenMark pair ⟨s,q,z,r,k,j⟩) ↔
      ∃ u, (if t = tokenMark pair ⟨s,q,z,r,k,j⟩ then some s else none) =
        some u ∧ u ∈ m.allowed
    by_cases ht : t = tokenMark pair ⟨s,q,z,r,k,j⟩
    · rw [if_pos ht]
      constructor
      · exact fun h' => ⟨s,rfl,h'.1⟩
      · rintro ⟨u,e,hu⟩
        exact ⟨(Option.some.inj e).symm ▸ hu,ht⟩
    · simp [ht]
  · have hb : ¬ _root_.Alias29.U2754.DigestP.good point2752
        (_root_.Alias29.U2754.DigestP.limbs w.toFin) :=
      fun e => h ((good_iff w).mpr e)
    simp [Draw2754P.check, pick, h, hb]

def picked (pair : Node × Node) (w : BitVec 256) (p : Place) : Prop :=
  pick (tokenMark pair) w = some p

theorem read_eq_of_pick {pair : Node × Node} {w : BitVec 256} {p : Place}
    (hit : picked pair w p) : (Draw2754P.read point2752 w.toFin).1 = p := by
  by_cases h : good w
  · have hb := (good_iff w).mp h
    change _root_.Alias29.U2754.DigestP.good point2752
      (_root_.Alias29.U2754.DigestP.limbs w.toFin) at hb
    simp only [Draw2754P.read, dif_pos hb, layout_eq]
    simp only [picked, pick, dif_pos h] at hit
    generalize layout (⟨w,h⟩ : _root_.Uniform2752.Digest.Accepted) = v at hit ⊢
    rcases v with ⟨⟨s,q,z,r,k,j⟩,t⟩
    change s = p
    split at hit
    · exact Option.some.inj hit
    · cases hit
  · simp [picked, pick, h] at hit

theorem rare_iff_pick (pair : Node × Node) (data : Wide.SetData) (w : BitVec 256) :
    Wide.Scan2754P.good point2752 data (pairCarry pair) w.toFin = true ↔
      ∃ p, picked pair w p ∧ p ∈ Search.bare.allowed ∧ p ∈ data.s := by
  simp only [Wide.Scan2754P.good, Bool.and_eq_true, decide_eq_true_eq, check_iff_pick]
  constructor
  · rintro ⟨⟨p,hit,allow⟩,mem⟩
    exact ⟨p,hit,allow,read_eq_of_pick hit ▸ mem⟩
  · rintro ⟨p,hit,allow,mem⟩
    exact ⟨⟨p,hit,allow⟩,(read_eq_of_pick hit).symm ▸ mem⟩

def allowed (f : Failures) (t : Carry point2752) (p : Place) : Prop :=
  if h : strong f then p ∈ (Strong2754P.postedMasked point2752 (quietScan t) f h).m.allowed
  else if z : usable f then p ∈ Search.bare.allowed ∧ p ∈ (Wide.data z).s
  else False

abbrev keep (f : Failures) : Finset Place :=
  Census.keep f.leaf f.branch f.suffix f.top

theorem allowed_iff_usable_keep (f : Failures) (t : Carry point2752) (p : Place) :
    allowed f t p ↔ usable f ∧ p ∈ keep f := by
  by_cases h : strong f
  · have z : usable f :=
      ⟨h.1, h.2.1.trans (by decide), h.2.2.1.trans (by decide),
        h.2.2.2.trans (by decide)⟩
    rw [allowed, dif_pos h]
    change p ∈ keep f ↔ usable f ∧ p ∈ keep f
    exact ⟨fun hp => ⟨z,hp⟩, And.right⟩
  · by_cases z : usable f
    · rw [allowed, dif_neg h, dif_pos z]
      change (p ∈ Search.bare.allowed ∧ p ∈ keep f) ↔ usable f ∧ p ∈ keep f
      exact ⟨fun hp => ⟨z,hp.2⟩, fun hp => ⟨Search.anyPlace p,hp.2⟩⟩
    · simp [allowed, h, z]

private theorem isSome_screened {A : Type} (f : A → Bool) (x : A) :
    (screened f x).isSome = f x := by
  cases e : f x <;> simp [screened,e]

theorem decoder_isSome_iff_pick (pair : Node × Node) (f : Failures) (w : BitVec 256) :
    (decoderP point2752 (quietScan (pairCarry pair)) f w).isSome = true ↔
      ∃ p, picked pair w p ∧ allowed f (pairCarry pair) p := by
  by_cases h : strong f
  · simp only [decoderP, allowed, dif_pos h, Function.comp_apply, isSome_screened]
    exact check_iff_pick pair _ w
  · by_cases z : usable f
    · simp only [decoderP, allowed, dif_neg h, dif_pos z, Function.comp_apply, isSome_screened]
      exact rare_iff_pick pair _ w
    · simp [decoderP, allowed, h, z]

theorem signing_isSome_iff_pick {V : Type} (r : Signing) (menu : Menu V) (H : Hash)
    (k : Salt × Message) :
    (r.digest menu H k).isSome = true ↔
      ∃ p, picked r.pair (H (msg k.1 k.2)) p ∧ r.accepted p := by
  let w := H (msg k.1 k.2)
  change (((pick (tokenMark r.pair) w).bind
    (fun q => if held r.accepted q then some w.toFin else none)).isSome = true) ↔
    ∃ q, picked r.pair w q ∧ r.accepted q
  cases e : pick (tokenMark r.pair) w with
  | none => simp [picked, e]
  | some p =>
    by_cases h : r.accepted p <;> simp [held, picked, e, h]

theorem eq_true_iff_eq (a b : Bool) : a = b ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

theorem agree_iff_at_pick {pair : Node × Node} {w : BitVec 256}
    (A B : Place → Prop) :
    ((∃ p, picked pair w p ∧ A p) ↔ (∃ p, picked pair w p ∧ B p)) ↔
      ∀ p, picked pair w p → (A p ↔ B p) := by
  constructor
  · intro h p pickP
    constructor
    · intro ap
      obtain ⟨q,pickQ,bq⟩ := h.mp ⟨p,pickP,ap⟩
      unfold picked at pickQ pickP
      exact (Option.some.inj (pickQ.symm.trans pickP)) ▸ bq
    · intro bp
      obtain ⟨q,pickQ,aq⟩ := h.mpr ⟨p,pickP,bp⟩
      unfold picked at pickQ pickP
      exact (Option.some.inj (pickQ.symm.trans pickP)) ▸ aq
  · intro h
    exact ⟨fun ⟨p,e,ap⟩ => ⟨p,e,(h p e).mp ap⟩,
      fun ⟨p,e,bp⟩ => ⟨p,e,(h p e).mpr bp⟩⟩

end FrameDigest

private theorem screened_shape {A : Type} (f : A → Bool) (x : A) :
    screened f x = none ∨ screened f x = some x := by
  unfold screened
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem digest_shape {V : Type} (r : Signing) (menu : Menu V) (H : Hash)
    (k : Salt × Message) :
    r.digest menu H k = none ∨ r.digest menu H k = some (H (msg k.1 k.2)).toFin := by
  unfold Signing.digest
  dsimp only
  cases e : pick (_root_.Alias29.U2752.Signer.TopTokens.mark r.pair) (H (msg k.1 k.2)) with
  | none => simp [e]
  | some p =>
    simp only [e, Option.bind_some]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)

/-- The decoder which uses the service's own carry reads the exact same word. -/
theorem keep_service_word {V : Type} (r : Signing) (menu : Menu V) (H : Hash)
    (f : Failures) (k : Salt × Message)
    (live : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f) :
    let service : Signing := { r with accepted := fun p => p ∈ FrameDigest.keep f }
    service.digest menu H k =
      decoderP point2752 (quietScan (FrameDigest.pairCarry r.pair)) f (H (msg k.1 k.2)) := by
  intro service
  let w := H (msg k.1 k.2)
  let out := decoderP point2752 (quietScan (FrameDigest.pairCarry r.pair)) f w
  have same : (service.digest menu H k).isSome = out.isSome := by
    apply (FrameDigest.eq_true_iff_eq _ _).mpr
    unfold out
    rw [FrameDigest.signing_isSome_iff_pick, FrameDigest.decoder_isSome_iff_pick]
    simp only [FrameDigest.allowed_iff_usable_keep,live,true_and]
    <;> rfl
  have shape : out = none ∨ out = some w.toFin := by
    unfold out decoderP
    split
    · exact screened_shape _ _
    · split
      · exact screened_shape _ _
      · exact Or.inl rfl
  change service.digest menu H k = out
  have actual : service.digest menu H k = none ∨ service.digest menu H k = some w.toFin :=
    digest_shape service menu H k
  rcases actual with h | h <;> rcases shape with e | e <;> rw [h,e] at same ⊢ <;> first | rfl | cases same

#print axioms keep_service_word

variable (a : Adversary signSub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

theorem reference_frame {coin : Draw} (u : Snapshot (domain a Q) coin) (k : Salt × Message) :
    u.reference (bank a Q) (msg k.1 k.2) = observedWords a Q u.posteriorOrdinary k := by
  rw [u.reference_eq_extend (bank a Q)]
  simp only [extend, dif_pos (messages a Q k.1 k.2)]
  refine untouched _ _ _ _ _ _ ?_
  intro p eq
  rw [seedEq] at eq
  have low := request_low (installationSeed 0) p
  rw [eq, msg_low] at low
  omega

theorem frameDecoder_shape (raw : Alias29.U2754.Images.RawTable)
    (h : Tables (domain a Q)) (s : SeedWords) (w : BitVec 256) :
    frameDecoder a Q input raw h s w = none ∨ frameDecoder a Q input raw h s w = some w.toFin := by
  unfold frameDecoder decoderP
  split
  · exact screened_shape _ _
  · split
    · exact screened_shape _ _
    · exact Or.inl rfl

private theorem digest_frame_iff_of_word {coin : Draw} {V : Type} (u : Snapshot (domain a Q) coin)
    (signing : Signing) (menu : Menu V) (s : SeedWords) (k : Salt × Message)
    (H : Hash) (word : H (msg k.1 k.2) = observedWords a Q u.posteriorOrdinary k) :
    let service := signing.digest menu H k
    let posterior := frameDecoder a Q input u.raw u.posteriorOrdinary s
      (observedWords a Q u.posteriorOrdinary k)
    service = posterior ↔ service.isSome = posterior.isSome := by
  intro service posterior
  constructor
  · intro h
    exact congrArg Option.isSome h
  · intro same
    let w := observedWords a Q u.posteriorOrdinary k
    have hs : service = none ∨ service = some w.toFin := by
      change signing.digest menu H k = none ∨
        signing.digest menu H k = some w.toFin
      rw [← word]
      exact digest_shape signing menu H k
    have hd : posterior = none ∨ posterior = some w.toFin :=
      frameDecoder_shape a Q input u.raw u.posteriorOrdinary s w
    rcases hs with ser | ser <;> rcases hd with dec | dec <;> simp_all

theorem digest_frame_iff {coin : Draw} {V : Type} (u : Snapshot (domain a Q) coin)
    (signing : Signing) (menu : Menu V) (s : SeedWords) (k : Salt × Message) :
    let service := signing.digest menu (u.reference (bank a Q)) k
    let posterior := frameDecoder a Q input u.raw u.posteriorOrdinary s
      (observedWords a Q u.posteriorOrdinary k)
    service = posterior ↔ service.isSome = posterior.isSome :=
  digest_frame_iff_of_word a Q input u signing menu s k
    (u.reference (bank a Q)) (reference_frame a Q u k)

open FrameDigest (allowed pairCarry picked)

theorem digest_frame_iff_at_pick {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message) :
    let r := posteriorRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p →
        (r.signing.accepted p ↔ allowed f (pairCarry r.signing.pair) p) := by
  intro r w f
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry r.signing.pair :=
    source_pair_carry a Q input u x owner menu
  rw [digest_frame_iff a Q input u r.signing r.menu x.1 k, FrameDigest.eq_true_iff_eq,
    FrameDigest.signing_isSome_iff_pick, reference_frame a Q u k, frameDecoder,
    carry_shift, carry, FrameDigest.decoder_isSome_iff_pick]
  exact FrameDigest.agree_iff_at_pick _ _

theorem digest_live_frame_iff_at_pick {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let r := posteriorRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p →
        (r.signing.accepted p ↔ p ∈ FrameDigest.keep f) := by
  intro r w f
  have ok : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive, decide_eq_true_eq] using on
  rw [digest_frame_iff_at_pick a Q input u x owner menu game shell tree rule k]
  simp only [FrameDigest.allowed_iff_usable_keep, ok, true_and]

theorem digest_live_frame_iff_paid_success {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let r := posteriorRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let y := shift a Q x.1 u.posteriorOrdinary
    let C := paidBase (bank a Q) input
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p →
        (r.signing.accepted p ↔ clearAt (bank a Q) C p y ∧
          C.ownerExitOne p (ownerCarry (bank a Q) C p y)
            (fun j => y ((layoutDeep (domain a Q)).leaf.block p j))) := by
  intro r w y C
  rw [digest_live_frame_iff_at_pick a Q input u x owner menu game shell tree rule k on]
  simp only [rowDecisions, FrameDigest.keep, mem_keep_decisions_iff]

theorem digest_live_frame_eq_of_success {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary x.1 = true)
    (words : ∀ i < total, u.reference (bank a Q) ((allSched 0).tp i (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp i (u.placed (bank a Q)))) :
    let r := posteriorRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    (r.signing.digest r.menu (u.reference (bank a Q)) k).isSome = true →
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w := by
  intro r w hit
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  have usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive,decide_eq_true_eq] using on
  obtain ⟨p,pickP,accepted⟩ :=
    (FrameDigest.signing_isSome_iff_pick r.signing r.menu (u.reference (bank a Q)) k).1 hit
  have kept : p ∈ FrameDigest.keep f :=
    posteriorWins_mem_shiftedKeep_of_trueReplies a Q input u x owner menu p words accepted
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry r.signing.pair :=
    source_pair_carry a Q input u x owner menu
  have decoder : (frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w).isSome = true := by
    rw [frameDecoder,carry_shift,carry,FrameDigest.decoder_isSome_iff_pick]
    exact ⟨p,by simpa only [reference_frame a Q u k] using pickP,
      (FrameDigest.allowed_iff_usable_keep f _ p).2 ⟨usable,kept⟩⟩
  exact (digest_frame_iff a Q input u r.signing r.menu x.1 k).2 (hit.trans decoder.symm)

theorem digest_live_frame_iff_reverse_reach {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary x.1 = true)
    (words : ∀ i < total, u.reference (bank a Q) ((allSched 0).tp i (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp i (u.placed (bank a Q)))) :
    let r := posteriorRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    r.signing.digest r.menu (u.reference (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p → p ∈ FrameDigest.keep f → r.signing.accepted p := by
  intro r w f
  rw [digest_live_frame_iff_at_pick a Q input u x owner menu game shell tree rule k on]
  exact ⟨fun eq p pickP => (eq p pickP).2,fun back p pickP =>
    ⟨posteriorWins_mem_shiftedKeep_of_trueReplies a Q input u x owner menu p words,back p pickP⟩⟩

theorem placed_frame_word {coin : Draw} (u : Snapshot (domain a Q) coin)
    (k : Salt × Message) :
    u.placed (bank a Q) (msg k.1 k.2) = observedWords a Q u.posteriorOrdinary k := by
  have low := msg_low k.2 k.1
  exact (placed_eq_reference_of_other_byte u (bank a Q) (q := msg k.1 k.2)
    (by omega) (by omega)).trans (reference_frame a Q u k)

theorem normalized_placed_eq_of_top_triples {D : Finset Query} {coin : Draw}
    (u : Snapshot D coin) (hb : bankBook ⊆ D)
    (triples : _root_.Alias29.U2752.Top.triples (evalWithAnswerFn (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed u.raw (u.placed hb))
          (layerLeaves 0 3 0)) =
        _root_.Alias29.U2752.Top.triples (evalWithAnswerFn (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed u.raw (u.reference hb))
          (layerLeaves 0 3 0))) :
    normalizedTop u.raw (u.placed hb) = normalizedTop u.raw (u.reference hb) := by
  have scan : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed hb) = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.reference hb) := by
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan
    rw [triples]
  have same (q : Query) (seen : q ∈ queryList (u.placed hb) (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed hb))) :
      u.placed hb q = u.reference hb q := by
    have cls := (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.treeList (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed hb)) (u.placed hb)
      (_root_.Alias29.U2752.Top.scan_queries _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scanTags _) q seen).2
    exact placed_eq_reference_of_unclassified u hb cls
  have run := (Uniform2752.Reader.FocusedFoot.queryList_and_eval_eq
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed hb)) (u.placed hb) (u.reference hb) same).2
  unfold normalizedTop
  rw [← scan,run]

theorem normalized_placed_eq_of_reference_scanInput {coin : Draw}
    (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    (reference : _root_.Alias29.U2752.Top.triples
        (evalWithAnswerFn (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.mixed u.raw (u.reference (bank a Q))) (layerLeaves 0 3 0)) =
      scanInput (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))) :
    normalizedTop u.raw (u.placed (bank a Q)) =
      normalizedTop u.raw (u.reference (bank a Q)) :=
  normalized_placed_eq_of_top_triples u (bank a Q)
    ((placed_top_triples_eq_scanInput a Q u seed).trans reference.symm)

/-- Run the top scan directly on the canonical measured endpoint tags. -/
def canonicalTagTopPair {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords) :
    Option (Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node) :=
  let tags := scanInput (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))
  (evalWithAnswerFn (u.reference (bank a Q)) (_root_.Alias29.U2752.Top.scanFull.run tags)).map _root_.Alias29.U2752.Top.scanFull.pair

theorem normalized_placed_eq_canonicalTagTopPair {coin : Draw}
    (u : Snapshot (domain a Q) coin) (seed : SeedWords) :
    normalizedTop u.raw (u.placed (bank a Q)) = canonicalTagTopPair a Q u seed := by
  let scan := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed (bank a Q))
  have tags : scan = _root_.Alias29.U2752.Top.scanFull.run
      (scanInput (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary))) := by
    change _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan u.raw (u.placed (bank a Q)) = _
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scan
    rw [placed_top_triples_eq_scanInput a Q u seed]
  have agree (q : Query) (seen : q ∈ queryList (u.placed (bank a Q)) scan) :
      u.placed (bank a Q) q = u.reference (bank a Q) q := by
    have off := (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.treeList scan (u.placed (bank a Q))
      (_root_.Alias29.U2752.Top.scan_queries _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scanTags _) q seen).2
    exact placed_eq_reference_of_unclassified u (bank a Q) off
  have run := (Uniform2752.Reader.FocusedFoot.queryList_and_eval_eq scan
    (u.placed (bank a Q)) (u.reference (bank a Q)) agree).2
  unfold normalizedTop canonicalTagTopPair
  rw [← tags,← run]

theorem placed_keep_digest_iff_tokens {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    let service : Signing := { r.signing with accepted := fun p => p ∈ FrameDigest.keep f }
    service.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, p ∈ FrameDigest.keep f → (picked src.pair w p ∨ picked old.pair w p) →
        markForLeaf src.pair p.2.2.2.val = markForLeaf old.pair p.2.2.2.val := by
  intro src old r w f service
  have word := placed_frame_word a Q u k
  have usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive,decide_eq_true_eq] using live
  have signing : (service.digest r.menu (u.placed (bank a Q)) k).isSome = true ↔
      ∃ p, picked service.pair w p ∧ service.accepted p := by
    rw [FrameDigest.signing_isSome_iff_pick,word]
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry old.pair :=
    source_pair_carry a Q input u x owner menu
  have decoder : (frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w).isSome = true ↔
      ∃ p, picked old.pair w p ∧ p ∈ FrameDigest.keep f := by
    rw [frameDecoder,carry_shift,carry,FrameDigest.decoder_isSome_iff_pick]
    simp only [FrameDigest.allowed_iff_usable_keep,usable,true_and]
  rw [digest_frame_iff_of_word a Q input u service r.menu x.1 k (u.placed (bank a Q)) word,
    ← FrameDigest.eq_true_iff_eq,signing,decoder]
  exact Uniform2752.Digest.KeptTokens.kept_agree_iff_tokens src.pair old.pair w
    (fun p => p ∈ FrameDigest.keep f)

#print axioms placed_keep_digest_iff_tokens

theorem placed_mask_digest_iff_at_pick {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (A : Uniform2752.Digest.Place → Prop) (k : Salt × Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let service : Signing := { r.signing with accepted := A }
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    tokenMark src.pair = tokenMark old.pair →
    (service.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked service.pair w p → (A p ↔ p ∈ FrameDigest.keep f)) := by
  intro src old r service w f marks
  have word := placed_frame_word a Q u k
  have usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive,decide_eq_true_eq] using live
  have signing : (service.digest r.menu (u.placed (bank a Q)) k).isSome = true ↔
      ∃ p, picked service.pair w p ∧ service.accepted p := by
    rw [FrameDigest.signing_isSome_iff_pick,word]
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry old.pair :=
    source_pair_carry a Q input u x owner menu
  have decoder : (frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w).isSome = true ↔
      ∃ p, picked service.pair w p ∧ p ∈ FrameDigest.keep f := by
    rw [frameDecoder,carry_shift,carry,FrameDigest.decoder_isSome_iff_pick]
    have mark : tokenMark service.pair = tokenMark old.pair := marks
    simp only [FrameDigest.picked,← mark,FrameDigest.allowed_iff_usable_keep,usable,true_and]
  rw [digest_frame_iff_of_word a Q input u service r.menu x.1 k (u.placed (bank a Q)) word,
    ← FrameDigest.eq_true_iff_eq,signing,decoder,FrameDigest.agree_iff_at_pick] <;> rfl

theorem placed_digest_live_frame_iff_at_pick {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    tokenMark src.pair = tokenMark old.pair →
    (r.signing.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p → (src.Wins (domain a Q) p ↔ p ∈ FrameDigest.keep f)) := by
  intro src old r w f marks
  exact placed_mask_digest_iff_at_pick a Q input u x owner menu game shell tree rule
    (src.Wins (domain a Q)) k live marks

theorem placed_digest_live_frame_iff_capped_visit {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let w := observedWords a Q u.posteriorOrdinary k
    let f := rowDecisions a Q input u.posteriorOrdinary x.1
    tokenMark src.pair = tokenMark old.pair →
    (r.signing.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w ↔
      ∀ p, picked r.signing.pair w p → p ∈ FrameDigest.keep f → HasCappedVisit src (domain a Q) p) := by
  intro src old r w f marks
  rw [placed_digest_live_frame_iff_at_pick a Q input u x owner menu game shell tree rule k live marks]
  constructor
  · intro agrees p hit kept
    exact wins_iff_capped_visit.mp ((agrees p hit).2 kept)
  · intro trace p hit
    exact ⟨posteriorPlacedWins_mem_shiftedKeep a Q input u x owner menu p,
      fun kept => wins_iff_capped_visit.mpr (trace p hit kept)⟩

private theorem classify_of_msgCoordinate {q : Query} (mem : q ∈ msgCoordinates) :
    classifyQuery q = .framed := by
  obtain ⟨⟨s,m⟩, _, rfl⟩ := Finset.mem_image.mp mem
  exact classify_msg s m

private theorem reference_eq_at_nonmessage_of_splice {D : Finset Query} {coin : Draw}
    (u v : Snapshot D coin) (hb : bankBook ⊆ D)
    (words : ↥msgCoordinates → BitVec 256)
    (raw : v.raw = u.raw) (ordinary : v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words)
    (q : Query) (offMsg : q ∉ msgCoordinates) :
    v.reference hb q = u.reference hb q := by
  rw [v.reference_eq_extend hb, u.reference_eq_extend hb, raw]
  by_cases inside : q ∈ D
  · by_cases coefficient : ∃ b, request (seed128 0) b = q
    · obtain ⟨b,rfl⟩ := coefficient
      simp only [extend, dif_pos inside]
      change install (seed128 0) D (Snapshot.cover hb 0) u.raw v.posteriorOrdinary
          (select (seed128 0) D (Snapshot.cover hb 0) b) =
        install (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary
          (select (seed128 0) D (Snapshot.cover hb 0) b)
      exact (Uniform2754.Calls.Fair.fill_at _ _ _ b).trans
        (Uniform2754.Calls.Fair.fill_at _ _ _ b).symm
    · have off (b : Address) : request (seed128 0) b ≠ q := fun eq => coefficient ⟨b,eq⟩
      simp only [extend, dif_pos inside]
      rw [untouched (seed128 0) D (Snapshot.cover hb 0) u.raw v.posteriorOrdinary ⟨q,inside⟩ off,
        untouched (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary ⟨q,inside⟩ off]
      simp only [ordinary, spliceMsg, dif_neg offMsg]
  · simp only [extend, dif_neg inside]

theorem normalized_top_pairs_eq_of_message_splice {coin : Draw}
    (u v : Snapshot (domain a Q) coin) (seed : SeedWords)
    (words : ↥msgCoordinates → BitVec 256)
    (raw : v.raw = u.raw) (ordinary : v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words) :
    normalizedTop v.raw (v.reference (bank a Q)) =
        normalizedTop u.raw (u.reference (bank a Q)) ∧
      normalizedTop v.raw (v.placed (bank a Q)) =
        normalizedTop u.raw (u.placed (bank a Q)) := by
  constructor
  · rw [← v.clean_pair_reference (bank a Q), ← u.clean_pair_reference (bank a Q),
      raw, ordinary, cleanTab_spliceMsg]
  · have same (q : Query) (off : q ∉ msgCoordinates) :
        v.reference (bank a Q) q = u.reference (bank a Q) q :=
      reference_eq_at_nonmessage_of_splice u v (bank a Q) words raw ordinary q off
    have tags : tau (bank a Q) 3 0 (shift a Q seed v.posteriorOrdinary) =
        tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary) := by
      rw [tau_shift_eq_reference a Q v seed 3 0 (by decide),
        tau_shift_eq_reference a Q u seed 3 0 (by decide)]
      funext i j
      have off : q_end 3 0 i j ∉ msgCoordinates := by
        intro mem
        have chain : chainKind (classifyQuery (q_end 3 0 i j)) := by
          unfold q_end
          rw [classify_chain _ (stop 3) 0 (by decide) (by decide)]
          trivial
        rw [classify_of_msgCoordinate mem] at chain
        exact chain
      rw [same _ off]
    rw [normalized_placed_eq_canonicalTagTopPair a Q v seed,
      normalized_placed_eq_canonicalTagTopPair a Q u seed]
    unfold canonicalTagTopPair
    rw [tags]
    let scan := _root_.Alias29.U2752.Top.scanFull.run (scanInput (tau (bank a Q) 3 0
      (shift a Q seed u.posteriorOrdinary)))
    have agree (q : Query) (seen : q ∈ queryList (v.reference (bank a Q)) scan) :
        v.reference (bank a Q) q = u.reference (bank a Q) q := by
      apply same
      intro mem
      have tree := (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.treeList scan (v.reference (bank a Q))
        (_root_.Alias29.U2752.Top.scan_queries _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.scanTags _) q seen).1
      rw [classify_of_msgCoordinate mem] at tree
      exact tree
    rw [(Uniform2752.Reader.FocusedFoot.queryList_and_eval_eq scan _ _ agree).2]

theorem exists_off_window_frame {V : Type} (src : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source V) (m : Message) :
    ∃ k : Salt × Message, k.2 = m ∧ ∀ n : Message, ∀ i : ℕ, i < 2^25 →
      (sourceSaltAt src n i, n) ≠ k := by
  let window : Finset Salt :=
    (Finset.range (2^25)).image (fun i => sourceSaltAt src m i)
  have bound : window.card ≤ 2^25 := by
    simpa [window] using Finset.card_image_le (Finset.range (2^25))
  have gap : ∃ salt : Salt, salt ∉ window := by
    by_contra none
    push_neg at none
    have all : (Finset.univ : Finset Salt) ⊆ window := by
      intro salt _
      exact none salt
    have count := Finset.card_le_card all
    have size : (Finset.univ : Finset Salt).card = 2^92 := by
      simp [Salt]
    omega
  obtain ⟨salt, gap⟩ := gap
  refine ⟨(salt,m), rfl, ?_⟩
  intro n i room equal
  have names : n = m := congrArg Prod.snd equal
  subst n
  have same : sourceSaltAt src m i = salt := congrArg Prod.fst equal
  apply gap
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr room, same⟩

theorem off_window_frame_mismatch {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message) (goodWord bad : BitVec 256)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true)
    (accepted : frameDecoder a Q input u.raw u.posteriorOrdinary x.1 goodWord =
      some goodWord.toFin) (invalid : ¬ Uniform2752.Digest.good bad)
    (outside : ∀ (m : Message) (i : ℕ), i < 2^25 →
      (sourceSaltAt (posteriorPlacedSourceWith a Q input u x owner menu) m i, m) ≠ k) :
    ∃ v : Snapshot (domain a Q) coin, v.raw = u.raw ∧ v.privateCoin = u.privateCoin ∧
      frameLive a Q input v.posteriorOrdinary x.1 = true ∧
      normalizedTop v.raw (v.reference (bank a Q)) =
        normalizedTop u.raw (u.reference (bank a Q)) ∧
      normalizedTop v.raw (v.placed (bank a Q)) =
        normalizedTop u.raw (u.placed (bank a Q)) ∧
      (let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
       r.signing.digest r.menu (v.placed (bank a Q)) k = none ∧
         frameDecoder a Q input v.raw v.posteriorOrdinary x.1
           (observedWords a Q v.posteriorOrdinary k) = some goodWord.toFin) := by
  let lookup : Salt × Message → BitVec 256 := fun j => if j = k then goodWord else bad
  let words := frameWords.symm lookup
  let v : Snapshot (domain a Q) coin :=
    ⟨u.raw, u.privateCoin, fun d =>
      if mem : d.val ∈ msgCoordinates then some (words ⟨d.val, mem⟩) else u.retained d⟩
  have ordinary : v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words := by
    funext d
    by_cases mem : d.val ∈ msgCoordinates <;> simp [v, Snapshot.posteriorOrdinary, spliceMsg, mem]
  have frames (j : Salt × Message) : observedWords a Q v.posteriorOrdinary j = lookup j := by
    rw [ordinary, observedWords_splice]
    change frameWords words j = lookup j
    exact congrFun (frameWords.apply_symm_apply lookup) j
  let src := posteriorPlacedSourceWith a Q input v x owner menu
  have absent (p : Place) : ¬ src.Wins (domain a Q) p := by
    apply not_wins_of_no_canonical_pick
    intro m i room
    let j : Salt × Message := (sourceSaltAt src m i, m)
    have different : j ≠ k := outside m i room
    change pick (tokenMark src.pair) (v.placed (bank a Q) (msg j.1 j.2)) ≠ some p
    rw [placed_frame_word a Q v j, frames j]
    simp [lookup, different, pick, invalid]
  have pairs := normalized_top_pairs_eq_of_message_splice a Q u v x.1 words rfl ordinary
  refine ⟨v, rfl, rfl, ?_, pairs.1, pairs.2, ?_⟩
  · unfold frameLive at live ⊢
    rw [ordinary, rowDecisions_splice]
    exact live
  · let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
    change r.signing.digest r.menu (v.placed (bank a Q)) k = none ∧
      frameDecoder a Q input v.raw v.posteriorOrdinary x.1
        (observedWords a Q v.posteriorOrdinary k) = some goodWord.toFin
    constructor
    · cases result : r.signing.digest r.menu (v.placed (bank a Q)) k with
      | none => rfl
      | some value =>
        have hit : (r.signing.digest r.menu (v.placed (bank a Q)) k).isSome = true := by
          simp [result]
        obtain ⟨p, _, win⟩ :=
          (FrameDigest.signing_isSome_iff_pick r.signing r.menu (v.placed (bank a Q)) k).mp hit
        exact (absent p win).elim
    · rw [frames k, ordinary, frameDecoder_splice]
      simpa [v, lookup] using accepted

theorem exists_off_window_frame_mismatch {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (m : Message) (goodWord bad : BitVec 256)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true)
    (accepted : frameDecoder a Q input u.raw u.posteriorOrdinary x.1 goodWord =
      some goodWord.toFin) (invalid : ¬ Uniform2752.Digest.good bad) :
    ∃ (k : Salt × Message) (v : Snapshot (domain a Q) coin),
      k.2 = m ∧ v.raw = u.raw ∧ v.privateCoin = u.privateCoin ∧
      frameLive a Q input v.posteriorOrdinary x.1 = true ∧
      normalizedTop v.raw (v.reference (bank a Q)) =
        normalizedTop u.raw (u.reference (bank a Q)) ∧
      normalizedTop v.raw (v.placed (bank a Q)) =
        normalizedTop u.raw (u.placed (bank a Q)) ∧
      (let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
       r.signing.digest r.menu (v.placed (bank a Q)) k = none ∧
         frameDecoder a Q input v.raw v.posteriorOrdinary x.1
           (observedWords a Q v.posteriorOrdinary k) = some goodWord.toFin) := by
  let src := posteriorPlacedSourceWith a Q input u x owner menu
  obtain ⟨k, target, outside⟩ := exists_off_window_frame src m
  obtain ⟨v, raw, coin, live', reference, placed, mismatch⟩ :=
    off_window_frame_mismatch a Q input u x owner menu game shell tree rule
      k goodWord bad live accepted invalid outside
  exact ⟨k, v, target, raw, coin, live', reference, placed, mismatch⟩

theorem live_keep_nonempty (f : Failures)
    (usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f) :
    (FrameDigest.keep f).Nonempty := by
  have bound := _root_.Alias29.usable f.leaf f.branch f.suffix f.top (Fintype.card_fin 512)
    usable.1 usable.2.1 usable.2.2.1 usable.2.2.2
  by_contra empty
  rw [_root_.Alias29.live_eq, Finset.sum_eq_zero] at bound
  · omega
  · intro p hp
    apply if_pos
    by_contra survives
    exact empty ⟨p,Finset.mem_filter.mpr ⟨hp,survives⟩⟩

theorem live_off_window_mismatch {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (m : Message)
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true)
    : ∃ goodWord : BitVec 256,
    ∃ (k : Salt × Message) (v : Snapshot (domain a Q) coin),
      k.2 = m ∧ v.raw = u.raw ∧ v.privateCoin = u.privateCoin ∧
      frameLive a Q input v.posteriorOrdinary x.1 = true ∧
      normalizedTop v.raw (v.reference (bank a Q)) =
        normalizedTop u.raw (u.reference (bank a Q)) ∧
      normalizedTop v.raw (v.placed (bank a Q)) =
        normalizedTop u.raw (u.placed (bank a Q)) ∧
      (let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
       r.signing.digest r.menu (v.placed (bank a Q)) k = none ∧
         frameDecoder a Q input v.raw v.posteriorOrdinary x.1
           (observedWords a Q v.posteriorOrdinary k) = some goodWord.toFin) := by
  let old := posteriorSourceWith a Q input u x owner menu
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  have usable : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
    simpa only [frameLive,decide_eq_true_eq] using live
  obtain ⟨p,kept⟩ := live_keep_nonempty f usable
  obtain ⟨w,hit⟩ := Uniform2752.Digest.KeptTokens.exists_picked old.pair p
  have carry : Uniform2752.Reader.ConcreteKernel.InstalledPosterior.carryOfTop
      u.raw u.posteriorOrdinary = pairCarry old.pair :=
    source_pair_carry a Q input u x owner menu
  have on : (frameDecoder a Q input u.raw u.posteriorOrdinary x.1 w).isSome = true := by
    rw [frameDecoder,carry_shift,carry,FrameDigest.decoder_isSome_iff_pick]
    exact ⟨p,hit,(FrameDigest.allowed_iff_usable_keep _ _ _).mpr ⟨usable,kept⟩⟩
  rcases frameDecoder_shape a Q input u.raw u.posteriorOrdinary x.1 w with off | accepted
  · simp [off] at on
  exact ⟨w,exists_off_window_frame_mismatch a Q input u x owner menu game shell tree rule
    m w _ live accepted Uniform2752.Digest.KeptTokens.all_ones_invalid⟩

#print axioms live_keep_nonempty
#print axioms live_off_window_mismatch

/-- Universal readback over message coordinates forces both compared tokens.
The observations at one fixed salt and message suffice. -/
theorem keep_splice_iff_marks {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message) (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    (∀ (v : Snapshot (domain a Q) coin) (words : ↥msgCoordinates → BitVec 256),
      v.raw = u.raw → v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words →
      let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
      let f := rowDecisions a Q input v.posteriorOrdinary x.1
      let service : Signing := { r.signing with accepted := fun p => p ∈ FrameDigest.keep f }
      service.digest r.menu (v.placed (bank a Q)) k =
        frameDecoder a Q input v.raw v.posteriorOrdinary x.1
          (observedWords a Q v.posteriorOrdinary k)) ↔
      tokenMark src.pair = tokenMark old.pair := by
  intro src old
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  have test (v : Snapshot (domain a Q) coin) (words : ↥msgCoordinates → BitVec 256)
      (raw : v.raw = u.raw) (ordinary : v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words) :
      let r := posteriorPlacedRowWith a Q input v x owner menu game shell tree rule
      let g := rowDecisions a Q input v.posteriorOrdinary x.1
      let service : Signing := { r.signing with accepted := fun p => p ∈ FrameDigest.keep g }
      let w := frameWords words k
      service.digest r.menu (v.placed (bank a Q)) k =
        frameDecoder a Q input v.raw v.posteriorOrdinary x.1
          (observedWords a Q v.posteriorOrdinary k) ↔
        ∀ p, p ∈ FrameDigest.keep f → (picked src.pair w p ∨ picked old.pair w p) →
          markForLeaf src.pair p.2.2.2.val = markForLeaf old.pair p.2.2.2.val := by
    have on : frameLive a Q input v.posteriorOrdinary x.1 = true := by
      unfold frameLive at live ⊢
      rw [ordinary,rowDecisions_splice]
      exact live
    have pairs := normalized_top_pairs_eq_of_message_splice a Q u v x.1 words raw ordinary
    have placed : (posteriorPlacedSourceWith a Q input v x owner menu).pair = src.pair :=
      congrArg (fun z => Option.getD z (0,0)) pairs.2
    have reference : (posteriorSourceWith a Q input v x owner menu).pair = old.pair :=
      congrArg (fun z => Option.getD z (0,0)) pairs.1
    intro r g service w
    have same : g = f := by
      unfold g f
      rw [ordinary,rowDecisions_splice]
    have word : observedWords a Q v.posteriorOrdinary k = w := by
      rw [ordinary,observedWords_splice]
    refine (placed_keep_digest_iff_tokens a Q input v x owner menu game shell tree rule k on).trans ?_
    simp only [placed,reference,word,show rowDecisions a Q input v.posteriorOrdinary x.1 = f from same]
  constructor
  · intro agree
    have forced (p : Place) (mem : p ∈ FrameDigest.keep f) :
        markForLeaf src.pair p.2.2.2.val = markForLeaf old.pair p.2.2.2.val := by
      obtain ⟨w,hit⟩ := Uniform2752.Digest.KeptTokens.exists_picked src.pair p
      let words := frameWords.symm (fun _ => w)
      let v : Snapshot (domain a Q) coin :=
        ⟨u.raw,u.privateCoin,fun d =>
          if mem : d.val ∈ msgCoordinates then some (words ⟨d.val,mem⟩) else u.retained d⟩
      have ordinary : v.posteriorOrdinary = spliceMsg u.posteriorOrdinary words := by
        funext d
        by_cases h : d.val ∈ msgCoordinates <;> simp [v,Snapshot.posteriorOrdinary,spliceMsg,h]
      apply (test v words rfl ordinary).mp (agree v words rfl ordinary) p mem
      left
      rw [show frameWords words k = w from congrFun (frameWords.apply_symm_apply (fun _ => w)) k]
      exact hit
    have use : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable f := by
      simpa only [frameLive,decide_eq_true_eq] using live
    obtain ⟨⟨p,hp,lt⟩,⟨q,hq,ge⟩⟩ := Uniform2752.Digest.KeptTokens.both_sides
      f.leaf f.branch f.suffix f.top use.1 use.2.1 use.2.2.1 use.2.2.2
    exact Uniform2752.Digest.KeptTokens.marks_of_both lt ge
      (forced p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
      (forced q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩))
  · intro marks v words raw ordinary
    apply (test v words raw ordinary).mpr
    intro p _ _
    obtain ⟨w,hit⟩ := Uniform2752.Digest.KeptTokens.exists_picked src.pair p
    apply (Uniform2752.Digest.KeptTokens.picked_other_iff_token old.pair hit).mp
    unfold Uniform2752.Digest.KeptTokens.picked at hit ⊢
    rw [← marks]
    exact hit

#print axioms keep_splice_iff_marks

theorem placed_digest_live_frame_eq_after_digest_misses {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (m : Message) (i : ℕ) (room : i < 2^25) {trial : Trial Empty}
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let k := (sourceSaltAt src m i,m)
    src.Fits (domain a Q) trial →
    tokenMark src.pair = tokenMark old.pair →
    (∀ j < i, sourcePickAt src m j = none) →
    (∀ p, sourcePickAt src m i = some p → src.menu.active p) →
    r.signing.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 (observedWords a Q u.posteriorOrdinary k) := by
  intro src old r k fit marks prior active
  let f := rowDecisions a Q input u.posteriorOrdinary x.1
  let w := observedWords a Q u.posteriorOrdinary k
  have word := placed_frame_word a Q u k
  have bridge (p : Place) (selected : picked r.signing.pair w p) :
      r.signing.accepted p ↔ p ∈ FrameDigest.keep f := by
    have hit : sourcePickAt src m i = some p := by
      unfold sourcePickAt
      change pick (tokenMark r.signing.pair) (u.placed (bank a Q) (msg k.1 k.2)) = some p
      rw [word]
      exact selected
    exact posteriorPlacedWins_iff_shiftedKeep_after_digest_misses a Q input u x owner menu p m i room
      fit (active p hit) prior hit
  exact (placed_digest_live_frame_iff_at_pick a Q input u x owner menu game shell tree
    rule k live marks).2 bridge

theorem placed_digest_live_frame_eq_at_firstPick {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (m : Message) {trial : Trial Empty}
    (live : frameLive a Q input u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q input u x owner menu
    let old := posteriorSourceWith a Q input u x owner menu
    let r := posteriorPlacedRowWith a Q input u x owner menu game shell tree rule
    let k := (sourceFirstSalt src m,m)
    src.Fits (domain a Q) trial →
    tokenMark src.pair = tokenMark old.pair →
    (∀ p, sourceFirstPick src m = some p → src.menu.active p) →
    r.signing.digest r.menu (u.placed (bank a Q)) k =
      frameDecoder a Q input u.raw u.posteriorOrdinary x.1 (observedWords a Q u.posteriorOrdinary k) := by
  intro src old r k fit marks active
  exact placed_digest_live_frame_eq_after_digest_misses a Q input u x owner menu game shell
    tree rule m 0 (by decide) live fit marks (fun j hj => (Nat.not_lt_zero j hj).elim) active

#print axioms placed_frame_word
#print axioms normalized_placed_eq_of_top_triples
#print axioms normalized_placed_eq_of_reference_scanInput
#print axioms normalized_placed_eq_canonicalTagTopPair
#print axioms placed_mask_digest_iff_at_pick
#print axioms placed_digest_live_frame_iff_at_pick
#print axioms placed_digest_live_frame_iff_capped_visit
#print axioms normalized_top_pairs_eq_of_message_splice
#print axioms exists_off_window_frame
#print axioms off_window_frame_mismatch
#print axioms exists_off_window_frame_mismatch
#print axioms placed_digest_live_frame_eq_after_digest_misses
#print axioms placed_digest_live_frame_eq_at_firstPick

theorem service_candidate_frame {coin : Draw} (u : Snapshot (domain a Q) coin)
    (i : Fin (decoded a Q input).N)
    (owner : SignedRow.PointOwner) (baseMenu : Menu SupplierVar)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source.ReceiptRule)
    (k : Salt × Message)
    (on : frameLive a Q input u.posteriorOrdinary ((decoded a Q input).dec u.raw u.posteriorOrdinary i).1 = true)
    (guards :
      let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
      let r := posteriorRowWith a Q input u x owner baseMenu game shell tree rule
      (r.signing.digest r.menu (u.reference (bank a Q)) k).isSome =
        (frameDecoder a Q input u.raw u.posteriorOrdinary x.1
          (observedWords a Q u.posteriorOrdinary k)).isSome) :
    let x := (decoded a Q input).dec u.raw u.posteriorOrdinary i
    let r := posteriorRowWith a Q input u x owner baseMenu game shell tree rule
    r.signing.shell.selector (k, r.signing.digest r.menu (u.reference (bank a Q)) k) =
      observedWords a Q u.posteriorOrdinary k := by
  intro x r
  obtain ⟨fib, option, read⟩ := decoded_live_frames a Q input u.raw u.posteriorOrdinary i on
  have same := (digest_frame_iff a Q input u r.signing r.menu x.1 k).mpr guards
  have select : r.signing.shell.selector = fib := by
    change (match x.2.2.2.2 with | none => shell | some selector => {shell with selector := selector}).selector = fib
    change x.2.2.2.2 = some fib at option
    rw [option] <;> rfl
  rw [select, same]
  exact read k

#print axioms digest_frame_iff
#print axioms digest_live_frame_iff_paid_success
#print axioms digest_live_frame_eq_of_success
#print axioms digest_live_frame_iff_reverse_reach
#print axioms service_candidate_frame

end
end Uniform2752.Reader.Prep.Measure.Snapshot
