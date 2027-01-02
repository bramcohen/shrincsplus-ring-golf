import ReaderInstalledMiddle2752

/-! Measured examined replies for an installed middle family. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Examined

open ShrincsGolf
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

#print axioms repliesFromInstalled_candWord

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Examined
