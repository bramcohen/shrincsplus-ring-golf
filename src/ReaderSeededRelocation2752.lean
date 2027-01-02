import ReaderJointOwnerReads2752
import ReaderSeededPopulation2752

/-! Realize a relocated decoder ticket in the installed member population. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedPerm2752_row)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_spec oldEligible)
open _root_.Uniform2752.Reader.SourceObservation (stripPrefix)
open _root_.Uniform2752.Reader.PM (mask quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (realignAfterDeep realignAfterDeep_mask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (DCell Tp deepAt deepQuery)
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (U available available_congr_of_issued_salts base form grantHide grantHideEq labels_eq labels_refillDeep
    labels_refillDeepSeed mask_deep_query msg_low operands ordinaryZeros proto refillDeep refillDeep_off_deep
    refillDeepSeed relocateDeepQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Count
  (vectorAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Count.Ordered
  (observed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (EligiblePaid offerCarryOf)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (DirectData OwnerInputs jointOwnerStartAt orderedCache orderedTable ordinaryHash ordinaryVector pinnedOffers)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open DirectColumn (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

/-- Invert the installed row permutation at a fresh row and put back the reserved prefix. -/
def memberOfFreshRow (e : SeededRows a Q input) (prefix : Tp (min 4 (Q - 2)))
    (live : rowFresh a Q input e = true) : SeededMember a Q input := by
  let T := seededTags a Q input
  let D := domain a Q
  let R := Fin (decoded a Q input).N
  let m := matchedPerm2752 (F a Q input) T a D R (rowFresh a Q input) (seededSame a Q input)
  let old := m.symm e
  refine ⟨(stripPrefix T a D Q R).symm (old, prefix), ?_⟩
  have event := (matchedPerm2752_spec (F a Q input) T a D R
    (rowFresh a Q input) (seededSame a Q input) old).2
  change rowFresh a Q input (m old) = oldEligible (F a Q input) T a D R old at event
  rw [show m old = e from m.apply_symm_apply e, live] at event
  exact of_decide_eq_true event.symm

theorem movedRow_memberOfFreshRow (e : SeededRows a Q input) (prefix : Tp (min 4 (Q - 2)))
    (live : rowFresh a Q input e = true) :
    movedRow a Q input (memberOfFreshRow a Q input e prefix live) = e := by
  unfold movedRow _root_.Uniform2752.Reader.ConcreteKernel.freshAtMember
  rw [liftedPerm2752_row]
  simp only [memberOfFreshRow, Equiv.apply_symm_apply]

/-- A relocated ticket gives a fresh row with the same observation head and reserved prefix. -/
theorem member_realign (u : SeededMember a Q input) (S' : SeedWords)
    (after : Tables (domain a Q))
    (agree : ∀ q : ↥(domain a Q),
      let e := movedRow a Q input u
      deepAt (base (rowValue a Q input e).1 (extend (domain a Q) ∅ e.2.2.1)) q.val = none →
        after q = e.2.2.1 q) :
    let e := movedRow a Q input u
    let x := rowValue a Q input e
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 S' e.2.2.1 after
    ∃ v : SeededMember a Q input,
      let g := movedRow a Q input v
      g.2.1 = e.2.1 ∧ g.2.2.2.1 = e.2.2.2.1 ∧ g.2.2.1 = aligned ∧
        rowValue a Q input g = (S', x.2) ∧ v.val.2.2.2.2.1 = u.val.2.2.2.2.1 ∧
        obsHead a Q input g = obsHead a Q input e := by
  intro e x aligned
  let y : Payload := (S', x.2)
  let pairing := decoded_fiber_realign a Q input e.2.1.1 e.2.2.1 after x y rfl agree
  let j := pairing ⟨e.2.2.2.2, rfl⟩
  let g : SeededRows a Q input := (e.1, e.2.1, aligned, e.2.2.2.1, j.val)
  have value : rowValue a Q input g = y := j.property
  obtain ⟨decisions, carry, words⟩ :=
    posterior_inputs_realign a Q input e.2.1.1 e.2.2.1 after x.1 S' agree
  have sourceFresh := movedRow_fresh a Q input u
  have live : rowFresh a Q input g = true := by
    change decide (usable (rowDecisions a Q input e.2.1.1 e.2.2.1 x.1)) = true at sourceFresh
    change decide (usable (rowDecisions a Q input e.2.1.1 aligned (rowValue a Q input g).1)) = true
    rw [value, ← decisions]
    exact sourceFresh
  have sameDecoder : rowDecoder a Q input e.2.1.1 e.2.2.1 x.1 =
      rowDecoder a Q input e.2.1.1 aligned S' := by
    simp only [rowDecoder, decisions, carry]
  have sameHead : obsHead a Q input g = obsHead a Q input e := by
    simp only [obsHead, rowShifted, targetDecoder_normalizedShift, value]
    rw [← sameDecoder, ← words]
  let v := memberOfFreshRow a Q input g u.val.2.2.2.2.1 live
  refine ⟨v, ?_⟩
  dsimp only
  rw [show movedRow a Q input v = g from movedRow_memberOfFreshRow a Q input g _ live]
  exact ⟨rfl, rfl, rfl, value, rfl, sameHead⟩

/-- The actual relocated member reads the same deep assignment as the relocated hash. -/
theorem member_realign_of_hash (u : SeededMember a Q input) (S' : SeedWords) (moved : Hash)
    (agree : ∀ q : Query,
      let e := movedRow a Q input u
      let H := extend (domain a Q) ∅ e.2.2.1
      deepAt (base (rowValue a Q input e).1 H) q = none → moved q = H q) :
    let e := movedRow a Q input u
    let x := rowValue a Q input e
    let aligned := realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 S' e.2.2.1
      (fun q => moved q.val)
    ∃ v : SeededMember a Q input,
      let g := movedRow a Q input v
      g.2.1 = e.2.1 ∧ g.2.2.2.1 = e.2.2.2.1 ∧ rowValue a Q input g = (S', x.2) ∧
        v.val.2.2.2.2.1 = u.val.2.2.2.2.1 ∧ obsHead a Q input g = obsHead a Q input e ∧
        g.2.2.1 = aligned ∧
        U S' (extend (domain a Q) ∅ g.2.2.1) = U S' moved := by
  intro e x aligned
  let D := domain a Q
  let after : Tables D := fun d => moved d.val
  have preserved (q : ↥D) (safe : deepAt (base x.1 (extend D ∅ e.2.2.1)) q.val = none) :
      after q = e.2.2.1 q := by
    simpa only [after, extend, dif_pos q.property] using agree q.val safe
  obtain ⟨v, raw, coin, table, payload, tape, head⟩ := member_realign a Q input u S' after preserved
  refine ⟨v, raw, coin, payload, tape, head, table, ?_⟩
  change U S' (extend D ∅ (movedRow a Q input v).2.2.1) = U S' moved
  rw [table]
  let book := quarter_book (bank a Q)
  change U S' (extend D ∅ aligned) = U S' moved
  apply Eq.symm
  apply labels_eq
  intro l _ _
  let c : DCell := (l, operands (U S' moved) l)
  have inside : deepQuery c ∈ D := bank a Q (Bank.included rfl)
  let q : ↥D := ⟨deepQuery c, inside⟩
  have same : aligned q = after q := calc
    aligned q = mask aligned q := (mask_deep_query aligned c inside).symm
    _ = mask after q := congrFun (realignAfterDeep_mask D book x.1 S' e.2.2.1 after) q
    _ = after q := mask_deep_query after c inside
  change moved (deepQuery c) = extend D ∅ aligned (deepQuery c)
  simpa only [after, q, extend, dif_pos inside] using same.symm

/-- Changing a nonseed deep word yields a paired member with exactly the updated operands. -/
theorem member_refillDeep (u : SeededMember a Q input) (l : Loc) (word : BitVec 256)
    (nonseed : form l ≠ .seed) (live : form l ≠ .out) :
    let e := movedRow a Q input u
    let x := rowValue a Q input e
    let H := extend (domain a Q) ∅ e.2.2.1
    let moved := refillDeep x.1 H l word
    ∃ v : SeededMember a Q input,
      let g := movedRow a Q input v
      g.2.1 = e.2.1 ∧ g.2.2.2.1 = e.2.2.2.1 ∧ rowValue a Q input g = x ∧
        v.val.2.2.2.2.1 = u.val.2.2.2.2.1 ∧ obsHead a Q input g = obsHead a Q input e ∧
        g.2.2.1 = realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 x.1 e.2.2.1
          (fun q => moved q.val) ∧
        U x.1 (extend (domain a Q) ∅ g.2.2.1) = Function.update (U x.1 H) l (deepOperand l word.toFin) := by
  intro e x H moved
  obtain ⟨v, raw, coin, payload, tape, head, table, labels⟩ := member_realign_of_hash a Q input u x.1 moved
    (refillDeep_off_deep x.1 H l word live)
  exact ⟨v, raw, coin, payload, tape, head, table,
    labels.trans (labels_refillDeep x.1 H l word nonseed live)⟩

/-- Changing a seed word yields a paired member with the corresponding updated seed and operands. -/
theorem member_refillDeepSeed (u : SeededMember a Q input) (l : Loc) (word : BitVec 256)
    (seed : form l = .seed) :
    let e := movedRow a Q input u
    let x := rowValue a Q input e
    let H := extend (domain a Q) ∅ e.2.2.1
    let S' := Function.update x.1 l word
    let moved := refillDeepSeed x.1 H l word
    ∃ v : SeededMember a Q input,
      let g := movedRow a Q input v
      g.2.1 = e.2.1 ∧ g.2.2.2.1 = e.2.2.2.1 ∧ rowValue a Q input g = (S', x.2) ∧
        v.val.2.2.2.2.1 = u.val.2.2.2.2.1 ∧ obsHead a Q input g = obsHead a Q input e ∧
        g.2.2.1 = realignAfterDeep (domain a Q) (quarter_book (bank a Q)) x.1 S' e.2.2.1
          (fun q => moved q.val) ∧
        U S' (extend (domain a Q) ∅ g.2.2.1) = Function.update (U x.1 H) l (deepOperand l word.toFin) := by
  intro e x H S' moved
  have preserved (q : Query) (off : deepAt (base x.1 H) q = none) : moved q = H q := by
    change H (relocateDeepQuery (U x.1 H) (Function.update (U x.1 H) l (deepOperand l word.toFin)) q) = H q
    rw [relocateDeepQuery, show deepAt (proto (U x.1 H)) q = none from off]
  obtain ⟨v, raw, coin, payload, tape, head, table, labels⟩ :=
    member_realign_of_hash a Q input u S' moved preserved
  exact ⟨v, raw, coin, payload, tape, head, table, labels.trans (labels_refillDeepSeed x.1 H l word seed)⟩

/-- The actual pinned ordered cache agrees on a pair of members related by quarter realignment. -/
theorem pinnedCache_realign (d : DirectData (SeededMember a Q input))
    (f : OwnerInputs (SeededMember a Q input)) (u v : SeededMember a Q input)
    (raw : v.val.2.1.1 = u.val.2.1.1) (after : Tables (domain a Q)) :
    letI := seededMemberTab a Q input
    let S := (d.row u).seed
    let S' := (d.row v).seed
    (∀ q : ↥(domain a Q), deepAt (base S (ordinaryHash u)) q.val = none → after q = MemberTab.tab u q) →
    MemberTab.tab v = realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' (MemberTab.tab u) after →
    orderedCache d (pinnedOffers input f) u = orderedCache d (pinnedOffers input f) v := by
  intro inst S S' agree table
  let H := ordinaryHash u
  let H' := ordinaryHash v
  have phys : H' = extend (domain a Q) ∅
      (realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' (MemberTab.tab u) after) :=
    congrArg (extend (domain a Q) ∅) table
  have snapshots : orderedTable d (pinnedOffers input f) u = orderedTable d (pinnedOffers input f) v := by
    funext p
    change observed p (ordinaryZeros S H p) H (jointOwnerStartAt input p (offerCarryOf u.val.2.1.1 H p))
        (∃ x : Paid, x.p = p ∧ EligiblePaid u.val.2.1.1 H x) =
      observed p (ordinaryZeros S' H' p) H' (jointOwnerStartAt input p (offerCarryOf v.val.2.1.1 H' p))
        (∃ x : Paid, x.p = p ∧ EligiblePaid v.val.2.1.1 H' x)
    rw [phys, raw]
    exact (orderedState_realign a Q input u.val.2.1.1 S S' (MemberTab.tab u) after agree p).1
  have vectors : ordinaryVector d.row u = ordinaryVector d.row v := by
    funext p
    change vectorAt p (ordinaryZeros S H p) H = vectorAt p (ordinaryZeros S' H' p) H'
    rw [phys]
    exact (orderedState_realign a Q input u.val.2.1.1 S S' (MemberTab.tab u) after agree p).2
  simp only [orderedCache, snapshots, vectors] <;> rfl

/-- The ordinary grants and hidden-slot tests are unchanged on every common history. -/
theorem ordinaryGrant_realign (u v : SeededMember a Q input) (S S' : SeedWords)
    (after : Tables (domain a Q)) (profile : P → Fin 3) (cap : ℕ → ℕ) :
    letI := seededMemberTab a Q input
    (∀ q : ↥(domain a Q), deepAt (base S (ordinaryHash u)) q.val = none → after q = MemberTab.tab u q) →
    MemberTab.tab v = realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' (MemberTab.tab u) after →
    available point2752 (ordinaryHash u) profile cap = available point2752 (ordinaryHash v) profile cap ∧
      grantHide profile cap (ordinaryHash u) = grantHide profile cap (ordinaryHash v) := by
  intro inst agree table
  have physical (q : Query) (low : q.2.toNat % 256 ≠ 231) : ordinaryHash u q = ordinaryHash v q := by
    change extend (domain a Q) ∅ (MemberTab.tab u) q = extend (domain a Q) ∅ (MemberTab.tab v) q
    rw [table]
    exact realignHash_eq_of_low a Q (MemberTab.tab u) after S S' agree q low
  constructor
  · funext es
    apply available_congr_of_issued_salts
    intro m sig _
    apply physical
    have low := msg_low m (_root_.Alias29.U2752.Signer.IssueWire.wire.salt sig)
    exact fun bad => (by decide : 3 ≠ 231) (low.symm.trans bad)
  · apply grantHideEq
    intro r m
    exact physical _ (fun bad => (by decide : 3 ≠ 231) ((msg_low m r).symm.trans bad))

#print axioms memberOfFreshRow
#print axioms movedRow_memberOfFreshRow
#print axioms member_realign
#print axioms member_realign_of_hash
#print axioms member_refillDeep
#print axioms member_refillDeepSeed
#print axioms pinnedCache_realign
#print axioms ordinaryGrant_realign
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
