import ReaderJointOwnerReads2752
import ReaderSeededPopulation2752
import ReaderInstalledWalkGates2752

/-! Realize a relocated decoder ticket in the installed member population. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open Uniform2754.Compiler (History)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open _root_.Alias29.U2754.Images (Bank installationSeed request)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedPerm2752_row)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_spec oldEligible rowBase)
open _root_.Uniform2752.Reader.SourceObservation (stripPrefix)
open _root_.Uniform2752.Reader.PM (mask quarter_book)
open _root_.Uniform2752.Reader.QuarterShift
  (realignAfterDeep realignAfterDeep_off_quarter realignAfterDeep_restore)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (DCell Lab Tp deepAt deepQuery deepRule miss ringQuery ring_shape shape_disj)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (class_cell isQuarter)
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)
open Uniform2754.Compiler.Tape.ReaderService.Account (UniformOn deepOperand)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Menu U available available_congr_of_issued_salts base extend_refillDeepTable form grantHide grantHideEq
    key_eq_of_upper_reads
    labels_eq labels_refillDeep labels_refillDeepSeed msg_low operands ordinaryZeros packet proto refillDeep
    refillDeep_at_packet refillDeep_off_deep refillDeep_restore refillDeepSeed refillDeepTable relocateDeepQuery
    relocateDeepQuery_involutive reply reply_refillDeep_of_other tickets treeAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Count
  (vectorAt)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Count.Ordered
  (observed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (EligiblePaid offerCarryOf)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (DirectData OwnerInputs carrier compiled directRows indexAt installedDraw jointOwnerStartAt memberScan
    orderedCache orderedTable ordinaryHash ordinaryVector pinnedOffers)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay (normalized)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.WalkGates
  (deep_rule_eq_of_label_change installedGridData installedWithMember installedWithMember_coordinates
    installed_requests_eq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.Event (Grant leafDeg mateDeg tapes)
open Short2755.Primary.RootGame.Alias29 (step)
open Uniform2754.Calls.Wire (widen)
open _root_.Uniform2752.Digest (Accepted)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (active other)
open _root_.Alias29.U2752.Verifier (Forward)
open _root_.Alias29.U2752.Verifier.RingDigits (rankOf routeOf)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (ReadsLowSlot lowSlot lowSlot_update_of_unread)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (packed)
open _root_.Alias29.Digest (Ticket)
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

theorem movedRow_base (u : SeededMember a Q input) :
    (movedRow a Q input u).2.1 = u.val.2.1 ∧ (movedRow a Q input u).2.2.2.1 = u.val.2.2.2.1 := by
  let T := seededTags a Q input
  let D := domain a Q
  let R := Fin (decoded a Q input).N
  let e := (stripPrefix T a D Q R u.val).1
  have baseEq := (matchedPerm2752_spec (F a Q input) T a D R
    (rowFresh a Q input) (seededSame a Q input) e).1
  unfold movedRow _root_.Uniform2752.Reader.ConcreteKernel.freshAtMember
  rw [liftedPerm2752_row]
  exact Prod.mk.inj (show rowBase T a D R _ = rowBase T a D R e from baseEq)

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
  refine (realignDeepLabels (bank a Q) x.1 S' e.2.2.1 after).trans ?_
  apply labels_eq
  intro l _ _
  let c : DCell := (l, operands (U S' (extend D ∅ after)) l)
  have inside : deepQuery c ∈ D := bank a Q (Bank.included rfl)
  change extend D ∅ after (deepQuery c) = moved (deepQuery c)
  simp only [after, extend, dif_pos inside]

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

private theorem relocate_off_quarter (old new : Loc → Lab) {q : Query}
    (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q) :
    ¬ ∃ r, isQuarter r ∧ ringQuery r = relocateDeepQuery old new q := by
  rintro ⟨r, quarter, address⟩
  have fixed : relocateDeepQuery old new (ringQuery r) = ringQuery r := by
    rw [relocateDeepQuery, (shape_disj (proto old) (ring_shape r)).1]
  have same := (relocateDeepQuery_involutive old new).injective (fixed.trans address)
  exact off ⟨r, quarter, same⟩

/-- Restoring the old nonseed reply inverts both the deep relocation and the quarter alignment. -/
theorem refillTable_realign_restore (S : SeedWords) (before : Tables (domain a Q))
    (l : Loc) (word : BitVec 256) (nonseed : form l ≠ .seed) (out : form l ≠ .out) :
    let D := domain a Q
    let book := quarter_book (bank a Q)
    let H := extend D ∅ before
    let after := refillDeepTable S before l word
    let aligned := realignAfterDeep D book S S before after
    let restored := refillDeepTable S aligned l (H (packet (U S H) l))
    realignAfterDeep D book S S aligned restored = before := by
  intro D book H after aligned restored
  let oldWord := H (packet (U S H) l)
  let A := extend D ∅ aligned
  let A₀ := extend D ∅ after
  have afterHash : A₀ = refillDeep S H l word :=
    extend_refillDeepTable (fun c => bank a Q (Bank.included rfl)) S before l word out
  have labels : U S A = U S A₀ := realignDeepLabels (bank a Q) S S before after
  have offSame (q : Query) (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q) : A q = A₀ q := by
    by_cases inD : q ∈ D
    · simpa only [A, A₀, extend, dif_pos inD] using
        realignAfterDeep_off_quarter D book S S before after ⟨q, inD⟩ off
    · simp only [A, A₀, extend, dif_neg inD]
  have restoreSame (q : Query) (off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q) :
      refillDeep S A l oldWord q = refillDeep S A₀ l oldWord q := by
    simp only [refillDeep, labels]
    split
    · rfl
    · exact offSame _ (relocate_off_quarter _ _ off)
  have recover : refillDeep S A₀ l oldWord = H := by
    rw [afterHash]
    exact refillDeep_restore S H l word nonseed out
  have quarterOff (K : Hash) {q : Query} (quarter : ∃ r, isQuarter r ∧ ringQuery r = q) :
      deepAt (base S K) q = none := by
    obtain ⟨r, _, rfl⟩ := quarter
    exact (shape_disj (base S K) (ring_shape r)).1
  apply realignAfterDeep_restore D book S S before after restored
  · intro q quarter
    have kept := refillDeep_off_deep S H l word out q.val (quarterOff H quarter)
    simpa only [after, refillDeepTable, H, extend, dif_pos q.property] using kept
  · intro q off
    change refillDeep S A l oldWord q.val = before q
    rw [restoreSame q.val off, recover]
    simp only [H, extend, dif_pos q.property]
  · intro q quarter
    have kept := refillDeep_off_deep S A l oldWord out q.val (quarterOff A quarter)
    simpa only [restored, refillDeepTable, A, extend, dif_pos q.property] using kept

def refillAligned (S : SeedWords) (before : Tables (domain a Q)) (l : Loc) (word : BitVec 256) :=
  realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S before (refillDeepTable S before l word)

/-- The concrete aligned refill preserves every other prescribed deep reply. -/
theorem refillAligned_reply_of_other (S : SeedWords) (before : Tables (domain a Q))
    (l r : Loc) (word : BitVec 256) (nonseed : form l ≠ .seed) (out : form l ≠ .out) (other : r ≠ l) :
    let D := domain a Q
    let H := extend D ∅ before
    let A := extend D ∅ (refillAligned a Q S before l word)
    reply S A (U S A) r = reply S H (U S H) r := by
  intro D H A
  let after := refillDeepTable S before l word
  let A₀ := extend D ∅ after
  have agree : U S A = U S A₀ := realignDeepLabels (bank a Q) S S before after
  have same : reply S A (U S A) r = reply S A₀ (U S A₀) r := by
    rw [agree]
    unfold reply
    split_ifs <;> try rfl
    exact realignDeepWord (bank a Q) S S before after (r, operands (U S A₀) r)
  have hash : A₀ = refillDeep S H l word :=
    extend_refillDeepTable (fun c => bank a Q (Bank.included rfl)) S before l word out
  rw [same, hash]
  exact reply_refillDeep_of_other S H l word nonseed out r other

/-- Earlier deep calls have the same rule after aligned refill while the varied word is unavailable. -/
theorem refillAligned_deep_rule {V V' : Type} (d : Menu V) (d' : Menu V')
    (S : SeedWords) (before : Tables (domain a Q)) (l : Loc) (word : BitVec 256)
    (nonseed : form l ≠ .seed) (out : form l ≠ .out) (es : History size) (c : DCell)
    (cap : ∀ j : Bottom.Row, d.cap j.val = (Bottom.cap j).val)
    (cap' : ∀ j : Bottom.Row, d'.cap j.val = (Bottom.cap j).val) :
    let D := domain a Q
    let H := extend D ∅ before
    let A := extend D ∅ (refillAligned a Q S before l word)
    d.release H es = d'.release A es → d.release H es l = false →
      deepRule (d.layer S H) es c = deepRule (d'.layer S A) es c := by
  intro D H A release hidden
  let after := refillDeepTable S before l word
  have afterHash : extend D ∅ after = refillDeep S H l word :=
    extend_refillDeepTable (fun c => bank a Q (Bank.included rfl)) S before l word out
  have labels : U S A = Function.update (U S H) l (deepOperand l word.toFin) := by
    calc
      U S A = U S (extend D ∅ after) := realignDeepLabels (bank a Q) S S before after
      _ = _ := by
        rw [afterHash]
        exact labels_refillDeep S H l word nonseed out
  exact deep_rule_eq_of_label_change d d' out es labels
    (fun r other => refillAligned_reply_of_other a Q S before l r word nonseed out other)
    cap cap' release hidden c

private theorem refillAligned_word (S : SeedWords) (before : Tables (domain a Q))
    (l : Loc) (word : BitVec 256) (nonseed : form l ≠ .seed) (out : form l ≠ .out) :
    let D := domain a Q
    let A := extend D ∅ (refillAligned a Q S before l word)
    A (packet (U S A) l) = word := by
  intro D A
  let H := extend D ∅ before
  let after := refillDeepTable S before l word
  let A₀ := extend D ∅ after
  have labels : U S A = U S A₀ := realignDeepLabels (bank a Q) S S before after
  have hash : A₀ = refillDeep S H l word :=
    extend_refillDeepTable (fun c => bank a Q (Bank.included rfl)) S before l word out
  rw [labels]
  have read : A (packet (U S A₀) l) = A₀ (packet (U S A₀) l) :=
    realignDeepWord (bank a Q) S S before after (l, operands (U S A₀) l)
  rw [read, hash, labels_refillDeep S H l word nonseed out]
  simpa only [if_pos rfl] using refillDeep_at_packet S H l word l out

/-- A class invariant under aligned nonseed refill has an exactly uniform selected word. -/
theorem word_law_of_realign_refill (S : SeedWords) (l : Loc) (nonseed : form l ≠ .seed)
    (out : form l ≠ .out) (s : Finset (Tables (domain a Q)))
    (closed : ∀ t ∈ s, ∀ w, refillAligned a Q S t l w ∈ s) :
    UniformOn s (fun t =>
      let H := extend (domain a Q) ∅ t
      (H (packet (U S H) l)).toFin) := by
  let obs := fun t : Tables (domain a Q) =>
    let H := extend (domain a Q) ∅ t
    (H (packet (U S H) l)).toFin
  change UniformOn s obs
  apply UniformOn.of_moves s obs (fun (_ y : Uniform2754.Menu.Answer) t =>
    refillAligned a Q S t l (BitVec.ofFin y))
  · intro x y t mem _
    refine ⟨closed t mem _, ?_⟩
    have hit := congrArg BitVec.toFin (refillAligned_word a Q S t l (BitVec.ofFin y) nonseed out)
    exact hit
  · intro x y t _ seen
    have oldWord : BitVec.ofFin x = extend (domain a Q) ∅ t
        (packet (U S (extend (domain a Q) ∅ t)) l) := by
      rw [← seen] <;> rfl
    rw [oldWord]
    exact refillTable_realign_restore a Q S t l (BitVec.ofFin y) nonseed out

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
  letI := seededMemberTab a Q input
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
  letI := seededMemberTab a Q input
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

/-- The compiled walk tree depends on the same ordinary upper reads and private coins. -/
theorem compiledTree_realign (d : DirectData (SeededMember a Q input))
    (u v : SeededMember a Q input) (S S' : SeedWords) (after : Tables (domain a Q))
    (raw : u.val.2.1.1 = v.val.2.1.1) (coin : u.val.2.2.2.1 = v.val.2.2.2.1) :
    letI := seededMemberTab a Q input
    (∀ q : ↥(domain a Q), deepAt (base S (ordinaryHash u)) q.val = none → after q = MemberTab.tab u q) →
    MemberTab.tab v = realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' (MemberTab.tab u) after →
    (compiled (directRows d (bank a Q)) Q u).tree = (compiled (directRows d (bank a Q)) Q v).tree := by
  intro inst agree table
  letI := seededMemberTab a Q input
  let H := ordinaryHash u
  let G := ordinaryHash v
  have hash : G = extend (domain a Q) ∅
      (realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S' (MemberTab.tab u) after) :=
    congrArg (extend (domain a Q) ∅) table
  have same := (key_eq_of_upper_reads u.val.2.1.1 H G (fun q upper => by
    have low : q.2.toNat % 256 ≠ 231 := by
      rcases (class_cell upper).2 with ⟨tag, _, _⟩ | ⟨tag, _⟩ <;> omega
    rw [hash]
    exact realignHash_eq_of_low a Q (MemberTab.tab u) after S S' agree q low)).2
  have keyEq : packetKey H ((memberScan u).getD (0,0)) = packetKey G ((memberScan v).getD (0,0)) := by
    change packetKey H ((normalized u.val.2.1.1 H).getD (0,0)) =
      packetKey G ((normalized v.val.2.1.1 G).getD (0,0))
    rw [← raw]
    exact same
  change treeAt a Q (coinAt _ a _ _ u.val) (packetKey H ((memberScan u).getD (0,0))) =
    treeAt a Q (coinAt _ a _ _ v.val) (packetKey G ((memberScan v).getD (0,0)))
  rw [keyEq]
  simp only [coinAt, privateTape, coin]

/-- The paired installed draw has the same tree, suffix, release and first-missing selectors. -/
theorem installedNonseedRefill (d : DirectData (SeededMember a Q input))
    (seedAt : ∀ u, (d.row u).seed = (rowValue a Q input (movedRow a Q input u)).1)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ domain a Q)
    (back : LocalPool (Rows (seededTags a Q input) a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N)) (domain a Q) (Q - 6) → Half → Half →
        Tables (domain a Q)) (l : Loc) (word : BitVec 256)
    (nonseed : form l ≠ .seed) (out : form l ≠ .out) :
    letI := seededMemberTab a Q input
    let rows := directRows d (bank a Q)
    let B := installedDraw rows Q sites back
    let GD := installedGridData rows Q sites back
    ∀ ω : {w : carrier rows Q sites // B.usable w},
      ∃ ω' : {w : carrier rows Q sites // B.usable w},
        B.tree ω = B.tree ω' ∧ B.suffix ω = B.suffix ω' ∧ GD.zavail ω = GD.zavail ω' ∧
          (GD.Δ ω').U = Function.update (GD.Δ ω).U l (deepOperand l word.toFin) ∧
          deepAt (GD.Δ ω) = deepAt (GD.Δ ω') ∧ (GD.Q ω).decode = (GD.Q ω').decode ∧
          ∀ es, miss (GD.Δ ω) es = miss (GD.Δ ω') es ∧
            (GD.Q ω).request (GD.zavail ω) es = (GD.Q ω').request (GD.zavail ω') es := by
  intro inst rows B GD ω
  letI := seededMemberTab a Q input
  let u := indexAt rows Q sites back ω
  let e := movedRow a Q input u
  let S := (rowValue a Q input e).1
  let H := extend (domain a Q) ∅ e.2.2.1
  let after := refillDeepTable S e.2.2.1 l word
  obtain ⟨v, rawMoved, coinMoved, value, _, _, table, labels⟩ :=
    member_refillDeep a Q input u l word nonseed out
  let g := movedRow a Q input v
  let ω' := installedWithMember rows Q sites back ω v
  obtain ⟨member, tape, tree⟩ := installedWithMember_coordinates rows Q sites back ω v
  have raw : u.val.2.1.1 = v.val.2.1.1 := congrArg Prod.fst
    ((movedRow_base a Q input u).1.symm.trans (rawMoved.symm.trans (movedRow_base a Q input v).1))
  have coin : u.val.2.2.2.1 = v.val.2.2.2.1 :=
    (movedRow_base a Q input u).2.symm.trans (coinMoved.symm.trans (movedRow_base a Q input v).2)
  have keep (q : ↥(domain a Q)) (off : deepAt (base S (ordinaryHash u)) q.val = none) :
      after q = MemberTab.tab u q := by
    simpa only [after, H, refillDeepTable, ordinaryHash, extend, dif_pos q.property] using
      refillDeep_off_deep S H l word out q.val off
  have tab : MemberTab.tab v =
      realignAfterDeep (domain a Q) (quarter_book (bank a Q)) S S (MemberTab.tab u) after := table
  have grant := (ordinaryGrant_realign a Q input u v S S after d.profile d.cap keep tab).1
  have sameSeed : (d.row v).seed = S := (seedAt v).trans (congrArg Prod.fst value)
  have sameTree : (compiled rows Q u).tree = (compiled rows Q v).tree := by
    apply compiledTree_realign a Q input d u v S S after raw coin keep tab
  have avail : GD.zavail ω = GD.zavail ω' := by
    change available point2752 (ordinaryHash u) d.profile d.cap =
      available point2752 (ordinaryHash (indexAt rows Q sites back ω')) d.profile d.cap
    rw [member]
    exact grant
  have atLabels : (GD.Δ ω').U = Function.update (GD.Δ ω).U l (deepOperand l word.toFin) := by
    change U (d.row (indexAt rows Q sites back ω')).seed (ordinaryHash (indexAt rows Q sites back ω')) =
      Function.update (U (d.row u).seed (ordinaryHash u)) l (deepOperand l word.toFin)
    rw [member, sameSeed, seedAt u]
    exact labels
  have select (es : History size) := installed_requests_eq rows Q sites back ω ω' es (congrFun avail es)
  exact ⟨ω', (tree sameTree.symm).symm, tape.symm, avail, atLabels,
    (select []).1, (select []).2.2.1, fun es => ⟨(select es).2.1, (select es).2.2.2⟩⟩

/-- A serialized lower slot is released by its issued ticket once the site and degree coincide. -/
theorem issuedLowSlot_available (A : Accepted) (p : P) (H : Hash) (es : History size)
    (profile : P → Fin 3) (cap : ℕ → ℕ) (i : ℕ) (l : Loc)
    (range : i = 1 ∨ 4 ≤ i ∧ i < 48)
    (t : ↥(tickets point2752 H es p))
    (guard : i = 1 → active A 45 = ((tapes (profile p) (fun t : ↥(tickets point2752 H es p) => t.val)).pos t 46).val ∧
      Forward.value A 46 + 13 = leafDeg (fun t : ↥(tickets point2752 H es p) => t.val) t)
    (mate : i ≠ 1 → let path := tapes (profile p) (fun t : ↥(tickets point2752 H es p) => t.val)
      other A (i - 2) = (step (path.pos t (i - 2)) (!(path.dir t (i - 2)))).val ∧
        Forward.value A (i - 2) = mateDeg (fun t : ↥(tickets point2752 H es p) => t.val) t (i - 2))
    (read : ReadsLowSlot A (widen (packed p)) i l) : available point2752 H profile cap es l = true := by
  let ts := fun t : ↥(tickets point2752 H es p) => t.val
  let path := tapes (profile p) ts
  obtain ⟨pos, read⟩ := read
  unfold available
  apply decide_eq_true
  refine ⟨p, pos, 1, ?_⟩
  rw [Grant]
  by_cases atGuard : i = 1
  · rw [if_pos atGuard] at read
    obtain ⟨row, site, deg⟩ := read
    obtain ⟨guardSite, guardDeg⟩ := guard atGuard
    exact .inr (.inr (.inl ⟨t, row, Fin.ext (site.trans guardSite), deg.trans guardDeg⟩))
  · rw [if_neg atGuard] at read
    obtain ⟨row, site, deg⟩ := read
    obtain ⟨mateSite, mateDegEq⟩ := mate atGuard
    have bound : l.2.1.val ≤ 45 := by omega
    refine .inr (.inl ⟨t, bound, ?_, ?_⟩)
    · change l.2.2.1 = step (path.pos t l.2.1.val) (!(path.dir t l.2.1.val))
      rw [row]
      exact Fin.ext (site.trans mateSite)
    · change l.2.2.2.val = mateDeg ts t l.2.1.val
      rw [row]
      exact deg.trans mateDegEq

/-- With matching seed and route fields, the signer and the ticket use the same active site. -/
theorem ticket_column_eq (A : Accepted) (k : Fin 3) (t : Ticket)
    (seed : Forward.seed A = (Short2755.Primary.RootGame.Alias29.Event.owner k t).val)
    (route : Forward.route A = t.1.2.val) (j : ℕ) :
    Forward.column (Forward.seed A) (Forward.route A) j =
      ((Short2755.Primary.RootGame.Alias29.Event.path k t).site j).val := by
  induction j with
  | zero => exact seed
  | succ j ih =>
    rw [Forward.column, ih, route]
    let dir := Forward.direction t.1.2.val j
    have small : dir < 2 := Forward.direction_lt t.1.2.val j
    have bit : (Short2755.Primary.RootGame.Alias29.Event.turn t j).toNat = dir := by
      change (decide (dir = 1)).toNat = dir
      by_cases one : dir = 1
      · simp [one]
      · have zero : dir = 0 := by omega
        simp [zero]
    change (2 * ((Short2755.Primary.RootGame.Alias29.Event.path k t).site j).val + dir) % 2049 =
      (step ((Short2755.Primary.RootGame.Alias29.Event.path k t).site j)
        (Short2755.Primary.RootGame.Alias29.Event.turn t j)).val
    rw [step, bit]

/-- The lower sibling site is the complementary turn of that same ticket path. -/
theorem ticket_sibling_eq (A : Accepted) (k : Fin 3) (t : Ticket)
    (seed : Forward.seed A = (Short2755.Primary.RootGame.Alias29.Event.owner k t).val)
    (route : Forward.route A = t.1.2.val) (j : ℕ) :
    other A j = (step ((Short2755.Primary.RootGame.Alias29.Event.path k t).site j)
      (!(Short2755.Primary.RootGame.Alias29.Event.turn t j))).val := by
  unfold other Forward.sibling
  rw [ticket_column_eq A k t seed route, route]
  let dir := Forward.direction t.1.2.val j
  have small : dir < 2 := Forward.direction_lt t.1.2.val j
  have bit : (!(Short2755.Primary.RootGame.Alias29.Event.turn t j)).toNat = 1 - dir := by
    change (!(decide (dir = 1))).toNat = 1 - dir
    by_cases one : dir = 1
    · simp [one]
    · have zero : dir = 0 := by omega
      simp [zero]
  rw [step, bit]

theorem accepted_read_ticket (A : Accepted) :
    (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 A.val.toFin).2 = (routeOf A, rankOf A) := by
  have good : _root_.Alias29.U2754.DigestP.good point2752 (_root_.Alias29.U2754.DigestP.limbs A.val.toFin) :=
    A.property
  rw [Short2755.Primary.RootGame.Alias29.Draw2754P.read, dif_pos good]
  rfl

private theorem ordinary_ticket_digit (t : Ticket) (j : ℕ) (below : j < 44) :
    _root_.Alias29.U2752.Verifier.RingDigits.digit (_root_.Alias29.Alphabet.decode t.2) j =
      Short2755.Primary.RootGame.Alias29.Event.digits t j := by
  let k : Fin 11 := ⟨j / 4, by omega⟩
  have atGroup (g : Fin 11) :
      _root_.Alias29.U2752.Verifier.RingDigits.symbol (_root_.Alias29.Alphabet.decode t.2) g.val =
      _root_.Alias29.Alphabet.word (Short2755.Primary.RootGame.Alias29.Paths.lookup g.val)
        ((Short2755.Primary.RootGame.Alias29.Paths.splitRanks t.2).1 g).val := by
    fin_cases g <;> rfl
  rw [_root_.Alias29.U2752.Verifier.RingDigits.digit, if_neg (by omega),
    Short2755.Primary.RootGame.Alias29.Event.digits,
    Short2755.Primary.RootGame.Alias29.Paths.ordinaryAt _ j k rfl]
  exact congrArg (fun w => _root_.Alias29.Alphabet.digit w (j % 4)) (atGroup k)

private theorem guard_ticket_digit (t : Ticket) :
    let v := Short2755.Primary.RootGame.Alias29.Event.last t
    let w := _root_.Alias29.U2752.Verifier.RingDigits.digit (_root_.Alias29.Alphabet.decode t.2)
    w 44 = v.a ∧ w 45 = v.b ∧ w 46 = v.c := by
  exact Short2755.Primary.RootGame.Alias29.PhysicalRanks.correctWord
    (Short2755.Primary.RootGame.Alias29.Paths.splitRanks t.2).2

/-- For the ticket read from the accepted digest, matching the owner depth identifies all low slots. -/
theorem issuedAcceptedLowSlot_available (A : Accepted) (p : P) (H : Hash) (es : History size)
    (profile : P → Fin 3) (cap : ℕ → ℕ) (i : ℕ) (l : Loc)
    (range : i = 1 ∨ 4 ≤ i ∧ i < 48) (depth : Forward.depth A = 4 + (profile p).val)
    (issued : (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 A.val.toFin).2 ∈
      tickets point2752 H es p)
    (read : ReadsLowSlot A (widen (packed p)) i l) : available point2752 H profile cap es l = true := by
  let t : ↥(tickets point2752 H es p) := ⟨_, issued⟩
  have fields : t.val = (routeOf A, rankOf A) := accepted_read_ticket A
  have seed : Forward.seed A = (Short2755.Primary.RootGame.Alias29.Event.owner (profile p) t.val).val := by
    simp only [Forward.seed, Short2755.Primary.RootGame.Alias29.Event.owner,
      Short2755.Primary.RootGame.Alias29.Event.width, fields, depth, pow_add] <;> rfl
  have route : Forward.route A = t.val.1.2.val := by simp only [Forward.route, fields]
  have values (j : ℕ) : Forward.value A j =
      _root_.Alias29.U2752.Verifier.RingDigits.digit (_root_.Alias29.Alphabet.decode t.val.2) j := by
    simp only [Forward.value, fields]
  obtain ⟨at44, at45, at46⟩ := guard_ticket_digit t.val
  apply issuedLowSlot_available A p H es profile cap i l range t _ _ read
  · intro _
    refine ⟨ticket_column_eq A (profile p) t.val seed route 46, ?_⟩
    rw [values 46, at46, leafDeg, Nat.add_comm]
  · intro notGuard
    refine ⟨ticket_sibling_eq A (profile p) t.val seed route (i - 2), ?_⟩
    rw [values, mateDeg]
    by_cases below : i - 2 < 44
    · rw [if_pos below]
      exact ordinary_ticket_digit t.val (i - 2) below
    · rw [if_neg below]
      by_cases last : i - 2 = 44
      · rw [if_pos last, last]
        exact at44
      · rw [if_neg last, show i - 2 = 45 by omega]
        exact at45

/-- A lower slot of an issued digest cannot read a location still unavailable after issuance. -/
theorem issuedAcceptedLowSlot_update (A : Accepted) (p : P) (H : Hash) (es : History size)
    (profile : P → Fin 3) (cap : ℕ → ℕ) (i : ℕ) (l : Loc) (u : Loc → Lab) (value : Lab)
    (range : i = 1 ∨ 4 ≤ i ∧ i < 48) (depth : Forward.depth A = 4 + (profile p).val)
    (issued : (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 A.val.toFin).2 ∈
      tickets point2752 H es p) (hidden : available point2752 H profile cap es l = false) :
    lowSlot A (widen (packed p)) u i = lowSlot A (widen (packed p)) (Function.update u l value) i := by
  apply lowSlot_update_of_unread
  intro read
  have seen := issuedAcceptedLowSlot_available A p H es profile cap i l range depth issued read
  rw [hidden] at seen <;> contradiction

#print axioms memberOfFreshRow
#print axioms movedRow_memberOfFreshRow
#print axioms movedRow_base
#print axioms member_realign
#print axioms member_realign_of_hash
#print axioms member_refillDeep
#print axioms member_refillDeepSeed
#print axioms refillTable_realign_restore
#print axioms word_law_of_realign_refill
#print axioms refillAligned_reply_of_other
#print axioms refillAligned_deep_rule
#print axioms pinnedCache_realign
#print axioms ordinaryGrant_realign
#print axioms compiledTree_realign
#print axioms installedNonseedRefill
#print axioms issuedLowSlot_available
#print axioms ticket_column_eq
#print axioms ticket_sibling_eq
#print axioms accepted_read_ticket
#print axioms issuedAcceptedLowSlot_available
#print axioms issuedAcceptedLowSlot_update
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
