import Uniform2754TransportPrefix
import Uniform2754TransportSite
namespace Uniform2754.Menu.Transport
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace QueueSite
variable {A : Type}
def pick (p : A × A) (b : Bool) := if b then p.2 else p.1
def side {B : Type} (q : Queue B B) (b : Bool) := if b then q.right else q.left

theorem member {q : Queue A A} (h : q.Reach) {p : A × A} (hp : p ∈ q.examined)
    (b : Bool) : pick p b ∈ side q b := by
  have e := (h.valid.pairs p.1 p.2).mp (List.mem_append_left _ hp)
  cases b
  · exact e.1
  · exact e.2

/-- One accepted owner. Only the examined prefix must pass the duplicate scan. -/
structure Accepted where
  top : Queue Half Half
  low : Bool → Queue Quarter Quarter
  good : top.Reach
  valid : ∀ b, (low b).Reach
  linked : ∀ b, side top b = (low b).examined
  chosen : Half × Half
  win : chosen ∈ top.examined
  quarters : Bool → Bool → Chain Quarter
  halves : Bool → Chain Half
  qc : ∀ b c, (quarters b c).scan [] (side (low b) c) = true
  hc : ∀ b, (halves b).scan [] (low b).examined = true

namespace Accepted
variable (a : Accepted)

theorem half_mem {p} (hp : p ∈ a.top.examined) (b : Bool) :
    pick p b ∈ (a.low b).examined := a.linked b ▸ member a.good hp b

theorem quarter_mem {b p} (hp : p ∈ (a.low b).examined) (c : Bool) :
    pick p c ∈ side (a.low b) c := member (a.valid b) hp c

def q (b c : Bool) := (a.quarters b c).site (side (a.low b) c)
  (pick (pick a.chosen b) c) (a.quarter_mem (a.half_mem a.win b) c) (a.qc b c)
def h (b : Bool) := (a.halves b).site (a.low b).examined
  (pick a.chosen b) (a.half_mem a.win b) (a.hc b)
end Accepted

abbrev Coord := (Bool × Bool × Fin 8) ⊕ (Bool × Fin 7)
variable {K : Type} (a : K → Accepted)
def marks : K × Coord → Mark
  | (k, .inl (b,c,d)) => ⟨Quarter, inferInstance, (a k).q b c, d.val, by omega⟩
  | (k, .inr (b,d)) => ⟨Half, inferInstance, (a k).h b, d.val+1, by omega⟩

theorem card (j : K × Coord) : (marks a j).excluded.card ≤ 24 := by
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · exact (Site.quarter_card ((a k).q b c) d.val).trans (by decide)
  · exact Site.half_card ((a k).h b) (d.val+1)

variable {A : Type} [DecidableEq A]
def slot (s : Site A Label) (i : A) : ↥s.seen :=
  if h : i ∈ s.seen then ⟨i,h⟩ else ⟨s.selected,s.mem⟩

theorem slot_val (s : Site A Label) {i : A} (hi : i ∈ s.seen) : (slot s i).val = i := by
  simp [slot,hi]

def quarter (k : K) (b c : Bool) (d : Fin 8) : Source (marks a) Half :=
  .marked (k,.inl (b,c,d)) (fun p => slot ((a k).q b c) p.1)
def half (k : K) (b : Bool) (d : Fin 7) : Source (marks a) Half :=
  .marked (k,.inr (b,d)) (slot ((a k).h b))
def root (k : K) (b : Bool) : Source (marks a) Half :=
  .fixed ((a k).h b |>.val 0)
def tok (i : Quarter) : Half := (i,0)

variable (x : K × Coord → Label) (k : K)
theorem quarter_val (b c : Bool) (d : Fin 8) {i} (hi : i ∈ side ((a k).low b) c) :
    value x (quarter a k b c d) (tok i) =
    Site.rename (pick (pick (a k).chosen b) c) (x (k,.inl (b,c,d)))
      (((a k).quarters b c).atDegree d.val) i := by
  have hm : i ∈ ((a k).q b c).seen := List.mem_toFinset.mpr hi
  change Site.rename _ _ _ (slot ((a k).q b c) i).val = _
  rw [slot_val _ hm]
  rfl

theorem half_val (b : Bool) (d : Fin 7) {i} (hi : i ∈ ((a k).low b).examined) :
    value x (half a k b d) i =
    Site.rename (pick (a k).chosen b) (x (k,.inr (b,d)))
      (((a k).halves b).atDegree (d.val+1)) i := by
  have hm : i ∈ ((a k).h b).seen := List.mem_toFinset.mpr hi
  change Site.rename _ _ _ (slot ((a k).h b) i).val = _
  rw [slot_val _ hm]
  rfl


theorem child_val (b c : Bool) {p} (hp : p ∈ ((a k).low b).examined) :
    value x (quarter a k b c 0) (tok (pick p c)) =
    if pick p c = pick (pick (a k).chosen b) c then x (k,.inl (b,c,0))
    else ((a k).quarters b c).atDegree 0 (pick p c) := by
  rw [quarter_val a x k b c 0 ((a k).quarter_mem hp c)]
  rfl

theorem all_pairs (b : Bool) (hx : ∀ j, (marks a j).ok (x j)) :
    (((a k).low b).examined.map fun p =>
       (value x (quarter a k b false 0) (tok p.1),
        value x (quarter a k b true 0) (tok p.2))).Nodup := by
  have h := pair_prefix ((a k).low b) ((a k).valid b) ((a k).q b false) ((a k).q b true)
    (fun _ hi => List.mem_toFinset.mpr hi) (fun _ hi => List.mem_toFinset.mpr hi)
    (((marks a (k,.inl (b,false,0))).ok_iff _).mp (hx _))
    (((marks a (k,.inl (b,true,0))).ok_iff _).mp (hx _))
  refine Eq.mpr (congrArg List.Nodup (List.map_congr_left ?_)) h
  intro p hp
  exact Prod.ext (child_val a x k b false hp) (child_val a x k b true hp)

/-- What remains after redaction at a single degree. -/
def disclosed (m : Mark) : Finset Label :=
  (m.a.seen.erase m.a.selected).image (m.a.val m.d)

theorem rivals_eq (m : Mark) : m.excluded = disclosed m := by
  ext y
  constructor
  · intro h
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    refine Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨?_,hi⟩,he⟩
    intro e
    exact hne (he.symm.trans (congrArg _ e))
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => hne (m.a.no_alias _ m.hd hm m.a.mem e),
      Finset.mem_image_of_mem _ hm⟩

def losses (s : Site A Label) (d : ℕ) := fun i =>
  if i ∈ s.seen ∧ i ≠ s.selected then some (s.val d i) else none

theorem agree {s t : Site A Label} {d : ℕ} (e : losses s d = losses t d) :
    (s.seen.erase s.selected).image (s.val d) =
    (t.seen.erase t.selected).image (t.val d) := by
  have iff (r : Site A Label) (y : Label) :
      y ∈ (r.seen.erase r.selected).image (r.val d) ↔ ∃ i, losses r d i = some y := by
    simp [losses, Finset.mem_image,ite_eq_iff, and_assoc,and_comm]
  ext y
  rw [iff,iff,e]

structure SameLoss (t : Accepted) (u : Accepted) : Prop where
  q : ∀ b c (d : Fin 8), losses (t.q b c) d.val = losses (u.q b c) d.val
  h : ∀ b (d : Fin 7), losses (t.h b) (d.val+1) = losses (u.h b) (d.val+1)

theorem fixed {a' : K → Accepted} (e : ∀ i, SameLoss (a i) (a' i)) :
    (fun j => (marks a j).excluded) = (fun j => (marks a' j).excluded) := by
  funext j
  rw [rivals_eq,rivals_eq]
  rcases j with ⟨i,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · exact agree ((e i).q b c d)
  · exact agree ((e i).h b d)

#print axioms all_pairs
#print axioms fixed
end QueueSite
end
end Uniform2754.Menu.Transport
