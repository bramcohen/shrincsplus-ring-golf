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
def losses (s : Site A Label) (d : ℕ) := fun i =>
 if i ∈ s.seen ∧ i ≠ s.selected then some (s.val d i) else none
structure SameLoss (t : Accepted) (u : Accepted) : Prop where
 q : ∀ b c (d : Fin 8), losses (t.q b c) d.val = losses (u.q b c) d.val
 h : ∀ b (d : Fin 7), losses (t.h b) (d.val+1) = losses (u.h b) (d.val+1)
end QueueSite
end
end Uniform2754.Menu.Transport
