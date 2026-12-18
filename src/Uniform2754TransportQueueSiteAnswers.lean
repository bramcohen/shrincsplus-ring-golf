import Uniform2754TransportQueueSiteRead
import Uniform2754TransportOwner
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
  (T : Table)

/-- Reductions at the concrete 512-bit addresses. -/
def raw (r : Wire.Ring) := label (T ⟨r.packet,r.bound⟩)
def steps (p : Position) (j : Fin 2) (i : Fin 256) (d : ℕ) (v : Menu.Label) :=
  if hd : d < 7 then raw T (Wire.unary p j i ⟨d,hd⟩ (encode v)) else v

abbrev Base := Position → Fin 256 → Bool → Menu.Label
def qchain (base : Base) (k : K) (b c : Bool) : Chain Quarter where
  first n := raw T (Wire.quarter (w.pos k) (w.qi k b c) n
    (encode (base (w.pos k) (w.qi k b c) false))
    (encode (base (w.pos k) (w.qi k b c) true)))
  step := steps T (w.pos k) 1 (w.qi k b c)

def hchain (base : Base) (k : K) (b : Bool) : Chain Half where
  first p := raw T (Wire.half (w.pos k) (w.hi k b)
    (encode ((w.qchain T base k b false).atDegree 0 p.1))
    (encode ((w.qchain T base k b true).atDegree 0 p.2)))
  step := steps T (w.pos k) 0 (w.hu k b)

def startBase := u.base (original (w.build a u))

structure FromTable : Prop where
  q : ∀ k b c, (a k).quarters b c = w.qchain T (w.startBase a u) k b c
  h : ∀ k b, (a k).halves b = w.hchain T (w.startBase a u) k b

def saved : Output K → Menu.Label
  | .nonce k b c n => ((a k).quarters b c).first n
  | .q k b c d n => ((a k).quarters b c).atDegree d.val n
  | .pair k b p => ((a k).halves b).first p
  | .h k b d p => ((a k).halves b).atDegree d.val p

theorem saved_chosen (j : K × Coord) :
    saved a (chosen a j) = original (w.build a u) j := by
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · simp only [chosen]
    split
    · rfl
    · rename_i hd
      have : d = 7 := Fin.ext (by simp; omega)
      subst d
      rfl
  · simp only [chosen]
    split
    · rfl
    · rename_i hd
      have : d = 6 := Fin.ext (by simp; omega)
      subst d
      rfl

theorem initial_q {k b c d i} (hi : i ∈ side ((a k).low b) c) :
    value (original (w.build a u)) (quarter a k b c d) (tok i) =
      ((a k).quarters b c).atDegree d.val i := by
  rw [quarter_val _ _ _ _ _ _ hi]
  unfold Site.rename
  split
  · subst i; rfl
  · rfl
theorem initial_h {k b d p} (hp : p ∈ ((a k).low b).examined) :
    value (original (w.build a u)) (half a k b d) p =
      ((a k).halves b).atDegree (d.val+1) p := by
  rw [half_val _ _ _ _ _ hp]
  unfold Site.rename
  split
  · subst p; rfl
  · rfl

def answer (r : Read Half) := label (T ((w.build a u).cell (original (w.build a u)) r))

theorem saved_answer (ht : w.FromTable a u T) {o : Output K} (ho : examined a o) :
    w.answer a u T (w.read o) = saved a o := by
  let x := original (w.build a u)
  cases o with
  | nonce k b c n =>
    rw [saved,ht.q]
    rfl
  | q k b c d n =>
    change raw T (Wire.unary (w.pos k) 1 (w.qi k b c) d
      (encode (w.operand a u x (.step (w.pos k) 1 (w.qi k b c) d) (tok n)))) = _
    rw [q_input,initial_q w a u ho,saved,Chain.chain _ _ d.isLt,ht.q]
    simp [qchain,steps,d.isLt]
  | h k b d p =>
    change raw T (Wire.unary (w.pos k) 0 (w.hu k b) d
      (encode (w.operand a u x (.step (w.pos k) 0 (w.hu k b) d) p))) = _
    rw [h_input,initial_h w a u ho,saved,Chain.chain _ _ d.isLt,ht.h]
    simp [hchain,steps,d.isLt]
  | pair k b p =>
    change raw T (Wire.half (w.pos k) (w.hi k b)
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) false) (tok p.1)))
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) true) (tok p.2)))) = _
    have l : p.1 ∈ side ((a k).low b) false := (a k).quarter_mem ho false
    have r : p.2 ∈ side ((a k).low b) true := (a k).quarter_mem ho true
    rw [c_input,c_input,initial_q w a u l,initial_q w a u r,saved,ht.h,ht.q,ht.q]
    rfl

#print axioms saved_answer

theorem actual_mark (ht : w.FromTable a u T) (j : K × Coord) :
    w.answer a u T (w.addr a j) = original (w.build a u) j :=
  (w.saved_answer a u T ht (chosen_examined a j)).trans (w.saved_chosen a u j)

/-- The full table is a reference for forming the exposed list only.
The observation itself restricts this function to ordinary first reads. -/
def recorded : Setup K S := {u with fixed := w.answer a u T}

theorem unchanged (ht : w.FromTable a u T) : w.FromTable a (w.recorded a u T) T :=
  ⟨ht.q,ht.h⟩
theorem unchangedAnswer (r : Read Half) :
    w.answer a (w.recorded a u T) T r = (w.recorded a u T).fixed r := rfl

variable [Fintype K] [DecidableEq K]

theorem original_iff (ht : w.FromTable a u T)
    (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2) :
    T ∈ (w.ownerSlice a u covers).cells (original (w.build a u)) ↔
      ∀ r ∈ w.ordinary a ((w.build a u).trace (original (w.build a u))).2,
        w.answer a u T r = u.fixed r := by
  refine ((w.ownerSlice a u covers).agrees (a:=T) (w.ownerSlice a u covers).good).trans ?_
  change (∀ r ∈ ((w.build a u).trace (original (w.build a u))).2, w.answer a u T r =
    evalTag (original (w.build a u)) (w.tag a u.fixed r)) ↔ _
  constructor
  · intro h r hr
    obtain ⟨hm,hn⟩ := (w.ordinary_iff a _ r).mp hr
    specialize h r hm
    rw [w.unmarked a _ hn] at h
    exact h
  · intro h r hr
    by_cases e : ∃ j, w.addr a j = r
    · obtain ⟨j,rfl⟩ := e
      rw [w.marked]
      exact w.actual_mark a u T ht j
    · rw [w.unmarked a _ (not_exists.mp e)]
      exact h r ((w.ordinary_iff a _ r).mpr ⟨hr,not_exists.mp e⟩)

theorem original_mem (ht : w.FromTable a u T)
    (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2)
    (equal : ∀ r, w.answer a u T r = u.fixed r) :
    T ∈ (w.ownerSlice a u covers).cells (original (w.build a u)) := by
  rw [w.original_iff a u T ht covers]
  exact fun r _ => equal r

theorem recorded_mem (ht : w.FromTable a u T)
    (covers : ∀ j, w.addr a j ∈ ((w.build a (w.recorded a u T)).trace
      (original (w.build a (w.recorded a u T)))).2) :
    T ∈ (w.ownerSlice a (w.recorded a u T) covers).cells
      (original (w.build a (w.recorded a u T))) := by
  rw [w.original_iff a _ T (w.unchanged a u T ht) covers]
  exact fun r _ => w.unchangedAnswer a u T r

#print axioms original_iff
#print axioms recorded_mem
end
end Uniform2754.Menu.Transport.QueueSite.Layout
