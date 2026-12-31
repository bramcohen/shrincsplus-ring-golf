import Uniform2754TransportQueueSite
import Uniform2754TransportPay
import Mathlib.Data.Fintype.Sum
namespace Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
abbrev Position := Uniform2754.Calls.Wire.Position
variable {K S : Type}
structure Layout (K : Type) where
 pos : K → Position
 owner : K → Fin 64
 unique : ∀ i j, pos i = pos j → owner i = owner j → i = j
namespace Layout
variable (w : Layout K)
def hi (k : K) (b : Bool) : Fin 128 :=
 ⟨2*(w.owner k).val+b.toNat, by cases b <;> simp <;> omega⟩
def qi (k : K) (b c : Bool) : Fin 256 :=
 ⟨2*(w.hi k b).val+c.toNat, by cases c <;> simp <;> omega⟩
def hu (k : K) (b : Bool) : Fin 256 :=
 ⟨(w.hi k b).val,by omega⟩
theorem split {n m : ℕ} {b c : Bool}
  (e : 2*n+b.toNat = 2*m+c.toNat) : n=m ∧ b=c := by
 cases b <;> cases c <;> simp at * <;> omega
theorem hinj {k l : K} {b c : Bool} (hp : w.pos k = w.pos l) (e : w.hi k b = w.hi l c) :
  k=l ∧ b=c := by
 have h := split (congrArg Fin.val e)
 exact ⟨w.unique _ _ hp (Fin.ext h.1), h.2⟩
theorem uinj {k l : K} {b c : Bool} (hp : w.pos k = w.pos l) (e : w.hu k b = w.hu l c) :
 k=l ∧ b=c := w.hinj hp (Fin.ext (congrArg (@Fin.val 256) e))
theorem qinj {k l : K} {b c d f : Bool} (hp : w.pos k = w.pos l) (e : w.qi k b d = w.qi l c f) :
  k=l ∧ b=c ∧ d=f := by
 have h := split (congrArg Fin.val e)
 have m : k=l ∧ b=c := w.hinj hp (Fin.ext h.1)
 exact ⟨m.1,m.2,h.2⟩
inductive Port (K : Type) where
 | q (k : K) (b c : Bool) (d : Fin 7)
 | h (k : K) (b : Bool) (d : Fin 7)
 | pair (k : K) (b c : Bool)
 | top (k : K) (b : Bool)
def field : Port K → Field
 | .q k b c d => .step (w.pos k) 1 (w.qi k b c) d
 | .h k b d => .step (w.pos k) 0 (w.hu k b) d
 | .pair k b c => .child (w.pos k) (w.hi k b) c
 | .top k b => .top (w.pos k) (w.owner k) b
theorem finj : Function.Injective w.field := by
 intro i j e
 cases i <;> cases j <;> simp [field] at e
 · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
   rw [e.2.2]
 · obtain ⟨rfl,rfl⟩ := w.uinj e.1 e.2.1
   rw [e.2.2]
 · obtain ⟨rfl,rfl⟩ := w.hinj e.1 e.2.1
   rw [e.2.2]
 · rw [w.unique _ _ e.1 e.2.1,e.2.2]
inductive Output (K : Type) where
 | nonce (k : K) (b c : Bool) (i : Quarter)
 | q (k : K) (b c : Bool) (d : Fin 7) (i : Quarter)
 | h (k : K) (b : Bool) (d : Fin 7) (p : Half)
 | pair (k : K) (b : Bool) (p : Half)
def read : Output K → Read Half
 | .nonce k b c i => .quarter (w.pos k) (w.qi k b c) i
 | .q k b c d i => .unary (w.pos k) 1 (w.qi k b c) d (tok i)
 | .h k b d p => .unary (w.pos k) 0 (w.hu k b) d p
 | .pair k b p => .half (w.pos k) (w.hi k b) (tok p.1) (tok p.2)
variable (a : K → Accepted)
def src : Port K → Source (marks a) Half
 | .q k b c d => quarter a k b c ⟨d.val+1,by omega⟩
 | .h k b d => half a k b d
 | .pair k b c => quarter a k b c 0
 | .top k b => root a k b
def fields (fallback : Field → Half → Label) : Field → Source (marks a) Half :=
 Function.extend w.field (src a) (fun f => .fixed (fallback f))
@[simp] theorem fields_eq (fallback) (p : Port K) :
  w.fields a fallback (w.field p) = src a p := w.finj.extend_apply _ _ _
def chosen : K × Coord → Output K
 | (k,.inl (b,c,d)) =>
   let i := pick (pick (a k).chosen b) c
   if h : d.val < 7 then .q k b c ⟨d.val,h⟩ i else .nonce k b c i
 | (k,.inr (b,d)) =>
   let p := pick (a k).chosen b
   if h : d.val+1 < 7 then .h k b ⟨d.val+1,h⟩ p else .pair k b p
def addr (j : K × Coord) := w.read (chosen a j)
def tag (fixed : Read Half → Label) : Read Half → Label ⊕ (K × Coord) :=
 Function.extend (w.addr a) Sum.inr (fun r => .inl (fixed r))
def hidden (r : Read Half) := decide (∃ j, w.addr a j = r)
def visibleTag (fixed : Read Half → Label) (r : Read Half) :
    Option Label ⊕ (Σ j, ↥(marks a j).a.seen) :=
 match w.tag a fixed r with
 | .inl v => .inl (output (w.hidden a) r v)
 | .inr j => .inr ⟨j,⟨(marks a j).a.selected,(marks a j).a.mem⟩⟩
structure Setup (K S : Type) where
 base : (K × Coord → Label) → Position → Fin 256 → Bool → Label
 fallback : Field → Half → Label
 fixed : Read Half → Label
 ctrl : Control (Read Half) S
 start : S
 fuel : ℕ
 accept : S × List (Read Half) → Prop
variable (u : Setup K S)
def build : Prefix (K × Coord) Half S where
 marks := marks a
 base := u.base
 fields := w.fields a u.fallback
 ctrl := u.ctrl
 start := u.start
 fuel := u.fuel
 shows := w.visibleTag a u.fixed
 accept := u.accept
variable [Fintype K] [DecidableEq K]
open Finset
omit [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
def examined : Output K → Prop
 | .nonce k b c i | .q k b c _ i => i ∈ side ((a k).low b) c
 | .h k b _ p | .pair k b p => p ∈ ((a k).low b).examined
omit [Fintype K] [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
omit [Fintype K] [DecidableEq K] in
end Layout
end
end Uniform2754.Menu.Transport.QueueSite
