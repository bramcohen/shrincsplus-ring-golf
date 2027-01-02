import ReaderInstalledMiddle2752

/-! Measured examined replies for an installed middle family. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Examined

open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (paint candWord)
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

private theorem unary_ring_eq {active : P → Prop} {r t : Ring}
    (hr : isUnary active r) (ht : isUnary active t)
    (slot : nextSlot r = nextSlot t) (arg : r.x = t.x) : r = t := by
  have pos := congrArg Slot.p slot
  have row := congrArg Slot.row slot
  have site := congrArg Slot.site slot
  have deg := congrArg Slot.degree slot
  change r.p = t.p at pos
  change r.row.val = t.row.val at row
  change r.site.val = t.site.val at site
  change r.degree.val + 1 = t.degree.val + 1 at deg
  apply Ring.unique
  simp [Ring.packet, Ring.serial, pos, row, site, deg, arg,
    hr.2.2.1, ht.2.2.1, hr.2.2.2, ht.2.2.2]

private theorem half_ring_eq {active : P → Prop} {r t : Ring}
    (hr : isHalf active r) (ht : isHalf active t)
    (slot : child r false = child t false) (left : r.x = t.x) (right : r.y = t.y) :
    r = t := by
  have pos := congrArg Slot.p slot
  have twice := congrArg Slot.site slot
  change r.p = t.p at pos
  change 2 * r.site.val + Bool.toNat false = 2 * t.site.val + Bool.toNat false at twice
  have site : r.site.val = t.site.val := by omega
  apply Ring.unique
  simp [Ring.packet, Ring.serial, pos, site, left, right,
    hr.2.1, ht.2.1, hr.2.2.1, ht.2.2.1, hr.2.2.2, ht.2.2.2]

variable {V : Type} (e : Examined V) (active : P → Prop) (h : Hash)

private def unaryReply (s : Slot) (i : e.idx s) : BitVec 256 :=
  if hit : ∃ r : Ring, isUnary active r ∧ nextSlot r = s ∧
      r.x = sourceLabel e.val (e.src s i) then
    h (ringQuery hit.choose)
  else 0

private def halfReply (s t : Slot) (i : e.idx s) (j : e.idx t) : BitVec 256 :=
  if hit : ∃ r : Ring, isHalf active r ∧ child r false = s ∧ child r true = t ∧
      r.x = sourceLabel e.val (e.src s i) ∧ r.y = sourceLabel e.val (e.src t j) then
    h (ringQuery hit.choose)
  else 0

private theorem unaryReply_eq (r : Ring) (valid : isUnary active r)
    (i : e.idx (nextSlot r)) (arg : r.x = sourceLabel e.val (e.src (nextSlot r) i)) :
    e.unaryReply active h (nextSlot r) i = h (ringQuery r) := by
  have hit : ∃ t : Ring, isUnary active t ∧ nextSlot t = nextSlot r ∧
      t.x = sourceLabel e.val (e.src (nextSlot r) i) := ⟨r, valid, rfl, arg⟩
  rw [unaryReply, dif_pos hit]
  rw [unary_ring_eq hit.choose_spec.1 valid hit.choose_spec.2.1
    (hit.choose_spec.2.2.trans arg.symm)]

private theorem halfReply_eq (r : Ring) (valid : isHalf active r)
    (i : e.idx (child r false)) (j : e.idx (child r true))
    (left : r.x = sourceLabel e.val (e.src (child r false) i))
    (right : r.y = sourceLabel e.val (e.src (child r true) j)) :
    e.halfReply active h (child r false) (child r true) i j = h (ringQuery r) := by
  have hit : ∃ t : Ring, isHalf active t ∧ child t false = child r false ∧
      child t true = child r true ∧ t.x = sourceLabel e.val (e.src (child r false) i) ∧
      t.y = sourceLabel e.val (e.src (child r true) j) := ⟨r, valid, rfl, rfl, left, right⟩
  rw [halfReply, dif_pos hit]
  rw [half_ring_eq hit.choose_spec.1 valid hit.choose_spec.2.1
    (hit.choose_spec.2.2.2.1.trans left.symm) (hit.choose_spec.2.2.2.2.trans right.symm)]

private def unaryReplies (s : Slot) : List (e.idx s × BitVec 256) :=
  (e.one s).map fun x => (x.1, e.unaryReply active h s x.1)

private def halfReplies (s t : Slot) : List (e.idx s × e.idx t × BitVec 256) :=
  (e.pair s t).map fun x => (x.1, x.2.1, e.halfReply active h s t x.1 x.2.1)

private theorem unaryReplies_value {s : Slot} {i : e.idx s} {w : BitVec 256}
    (mem : (i,w) ∈ e.unaryReplies active h s) : w = e.unaryReply active h s i := by
  unfold unaryReplies at mem
  obtain ⟨⟨a, _⟩, _, eq⟩ := List.mem_map.mp mem
  have hi : a = i := congrArg Prod.fst eq
  simpa only [hi] using (congrArg Prod.snd eq).symm

private theorem halfReplies_value {s t : Slot} {i : e.idx s} {j : e.idx t} {w : BitVec 256}
    (mem : (i,j,w) ∈ e.halfReplies active h s t) : w = e.halfReply active h s t i j := by
  unfold halfReplies at mem
  obtain ⟨⟨a,b,_⟩, _, eq⟩ := List.mem_map.mp mem
  have hi : a = i := congrArg Prod.fst eq
  have hj : b = j := congrArg (fun p : e.idx s × e.idx t × BitVec 256 => p.2.1) eq
  simpa only [hi, hj] using
    (congrArg (fun p : e.idx s × e.idx t × BitVec 256 => p.2.2) eq).symm

/-- Retain the installed candidate indices and labels, and attach the
reference reply at their unique matching query. -/
def repliesFromInstalled : Examined V :=
  { e with
    one := e.unaryReplies active h
    pair := e.halfReplies active h
    picked := by
      intro s t i j w mem
      unfold halfReplies at mem
      obtain ⟨⟨a,b,z⟩, old, _⟩ := List.mem_map.mp mem
      exact e.picked s t a b z old
    one_reply := fun _ _ _ _ hw hu =>
      (e.unaryReplies_value active h hw).trans (e.unaryReplies_value active h hu).symm
    pair_reply := fun _ _ _ _ _ _ hw hu =>
      (e.halfReplies_value active h hw).trans (e.halfReplies_value active h hu).symm }

theorem repliesFromInstalled_candWord :
    CandWord ((e.repliesFromInstalled active h).data active) h := by
  intro r c mem hit
  cases hk : kind active r with
  | none =>
    simp [data, middleData, raw, hk] at mem
  | unary =>
    simp only [data, middleData, raw, hk, singles, List.mem_map] at mem
    obtain ⟨⟨i,w⟩, had, rfl⟩ := mem
    have mk : ((e.repliesFromInstalled active h).data active).kind r = .unary := hk
    have arg : sourceLabel e.val (e.src (nextSlot r) i) = r.x := by
      simpa only [MData.Match, MData.ops, mk, List.map_cons, List.map_nil,
        List.cons.injEq, and_true, value, repliesFromInstalled] using hit
    exact (e.unaryReplies_value active h had).trans
      (e.unaryReply_eq active h r ((unary_iff active r).mp hk) i arg.symm)
  | half =>
    simp only [data, middleData, raw, hk, pairs, List.mem_map] at mem
    obtain ⟨⟨i,j,w⟩, had, rfl⟩ := mem
    have mk : ((e.repliesFromInstalled active h).data active).kind r = .half := hk
    have args : r.x = sourceLabel e.val (e.src (child r false) i) ∧
        r.y = sourceLabel e.val (e.src (child r true) j) := by
      unfold MData.Match MData.ops at hit
      simp only [mk, List.map_cons, List.map_nil, List.cons.injEq, and_true, value,
        repliesFromInstalled] at hit
      exact ⟨hit.1.symm, hit.2.symm⟩
    exact (e.halfReplies_value active h had).trans
      (e.halfReply_eq active h r ((half_iff active r).mp hk) i j args.1 args.2)

private theorem repliesFromInstalled_labels (r : Ring) :
    (((e.repliesFromInstalled active h).data active).cands r).map Prod.fst =
      ((e.data active).cands r).map Prod.fst := by
  cases hk : kind active r <;>
    simp [data, middleData, raw, hk, singles, pairs, repliesFromInstalled,
      unaryReplies, halfReplies, List.map_map, Function.comp_def]

private theorem presc_iff_labels (M : MData V) (r : Ring) :
    M.Presc r ↔ ∃ labels ∈ (M.cands r).map Prod.fst, labels.map M.srcVal = M.ops r := by
  constructor
  · rintro ⟨c, mem, matchedBlock⟩
    exact ⟨c.1, List.mem_map.mpr ⟨c, mem, rfl⟩, matchedBlock⟩
  · rintro ⟨labels, mem, matchedBlock⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact ⟨c, hc, matchedBlock⟩

private theorem word_of_candWord (M : MData V) (h : Hash) (cw : CandWord M h) (r : Ring) :
    M.word r = if M.Presc r then h (ringQuery r) else 0 := by
  by_cases present : M.Presc r
  · rw [MData.word, dif_pos present, if_pos present]
    exact cw r _ present.choose_spec.1 present.choose_spec.2
  · rw [MData.word, dif_neg present, if_neg present]

private def visibleLabels {sz : Sizes} (M : MData V) (hid : History sz → V → Prop)
    (es : History sz) (r : Ring) : Prop :=
  ∃ labels ∈ (M.cands r).map Prod.fst, labels.map M.srcVal = M.ops r ∧
    ¬ ∃ j, Src.var j ∈ labels ∧ hid es j

private theorem ans_of_candWord {sz : Sizes} (M : MData V) (h : Hash) (cw : CandWord M h)
    (hid : History sz → V → Prop) (es : History sz) (r : Ring) :
    M.ans hid es r = if visibleLabels M hid es r then some (h (ringQuery r)) else none := by
  let accepts := fun c : List (Src V) × BitVec 256 =>
    @decide (M.Match r c ∧ ¬ Skipped hid es c) (Classical.propDecidable _)
  change ((M.cands r).find? accepts).map Prod.snd = _
  cases found : (M.cands r).find? accepts with
  | none =>
    have absent : ¬ visibleLabels M hid es r := by
      rintro ⟨labels, mem, matchedBlock, seen⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      have accept : accepts c = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨matchedBlock, seen⟩
      exact List.find?_eq_none.mp found c hc accept
    simp [absent]
  | some c =>
    have mem := List.mem_of_find?_eq_some found
    have accept : M.Match r c ∧ ¬ Skipped hid es c :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.find?_some found)
    have visible : visibleLabels M hid es r :=
      ⟨c.1, List.mem_map.mpr ⟨c, mem, rfl⟩, accept.1, accept.2⟩
    simp [visible, cw r c mem accept.1]

private abbrev installedMiddle (h : Hash) (M : MData V) : MData V :=
  Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.middle h M

/-- The measured examined data and the installed middle agree at every
observable field, including the first unhidden matching reply. -/
theorem repliesFromInstalled_observations {sz : Sizes} (hid : History sz → V → Prop)
    (es : History sz) (r : Ring) (q : Query) :
    let measured := (e.repliesFromInstalled active h).data active
    let installed := installedMiddle h (e.data active)
    measured.decode q = installed.decode q ∧
      (measured.Presc r ↔ installed.Presc r) ∧
      measured.word r = installed.word r ∧
      measured.ans hid es r = installed.ans hid es r ∧
      (measured.Hit hid es r ↔ installed.Hit hid es r) := by
  let measured := (e.repliesFromInstalled active h).data active
  let installed := installedMiddle h (e.data active)
  have labels : (measured.cands r).map Prod.fst = (installed.cands r).map Prod.fst :=
    (e.repliesFromInstalled_labels active h r).trans (by
      simp [installed, installedMiddle,
        Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.middle,
        paint, List.map_map, Function.comp_def])
  have presc : measured.Presc r ↔ installed.Presc r := by
    rw [presc_iff_labels, presc_iff_labels, labels] <;> rfl
  have visible : visibleLabels measured hid es r ↔ visibleLabels installed hid es r := by
    unfold visibleLabels
    rw [labels] <;> rfl
  have cm : CandWord measured h := e.repliesFromInstalled_candWord active h
  have ci : CandWord installed h := candWord h (e.data active)
  refine ⟨rfl, presc, ?_, ?_, Iff.rfl⟩
  · rw [word_of_candWord measured h cm r, word_of_candWord installed h ci r, presc]
  · rw [ans_of_candWord measured h cm hid es r, ans_of_candWord installed h ci hid es r, visible]

#print axioms repliesFromInstalled_candWord
#print axioms repliesFromInstalled_observations

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Examined
