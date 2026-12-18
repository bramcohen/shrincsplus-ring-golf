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

theorem rinj : Function.Injective w.read := by
  intro i j e
  cases i <;> cases j <;> simp [read,tok] at e
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
    rw [e.2.2]
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
    rw [e.2.2.1,e.2.2.2]
  · obtain ⟨rfl,rfl⟩ := w.uinj e.1 e.2.1
    rw [e.2.2.1,e.2.2.2]
  · obtain ⟨rfl,rfl⟩ := w.hinj e.1 e.2.1
    rw [Prod.ext e.2.2.1 e.2.2.2]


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
theorem inj : Function.Injective (w.addr a) := by
  intro i j e
  have h := w.rinj e
  rcases i with ⟨i,⟨b,c,d⟩ | ⟨b,d⟩⟩ <;> rcases j with ⟨j,⟨u,v,t⟩ | ⟨u,t⟩⟩ <;>
    simp only [chosen] at h <;> split_ifs at h <;> simp at h <;> simp <;> grind

/-- Exactly one distinguished read for each selected degree. An unmarked read
carries its original reduction, including the extra bit for owner roots. -/
def tag (fixed : Read Half → Label) : Read Half → Label ⊕ (K × Coord) :=
  Function.extend (w.addr a) Sum.inr (fun r => .inl (fixed r))

theorem marked (fixed) (j) : w.tag a fixed (w.addr a j) = .inr j :=
  (w.inj a).extend_apply _ _ _

theorem unmarked (fixed) {r} (h : ∀ j, w.addr a j ≠ r) :
    w.tag a fixed r = .inl (fixed r) := by
  simp [tag,Function.extend,show ¬∃ j, w.addr a j = r by simpa using h]

theorem marked_iff (fixed) (r) (j) :
    w.tag a fixed r = .inr j ↔ r = w.addr a j := by
  by_cases h : ∃ i, w.addr a i = r
  · obtain ⟨i,rfl⟩ := h
    rw [w.marked,Sum.inr.injEq,(w.inj a).eq_iff]
  · rw [w.unmarked a fixed (not_exists.mp h)]
    simp [Ne.symm (not_exists.mp h j)]


def hidden (r : Read Half) := decide (∃ j, w.addr a j = r)

theorem hidden_eq (r) : w.hidden a r = true ↔ ∃ j, w.addr a j = r := by simp [hidden]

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

theorem visibleAt (x : K × Coord → Label) (r : Read Half) :
    (w.build a u).visible x r = output (w.hidden a) r (evalTag x (w.tag a u.fixed r)) := by
  simp only [Prefix.visible,build,visibleTag]
  cases e : w.tag a u.fixed r with
  | inl v => rfl
  | inr j =>
    have h := (w.marked_iff a u.fixed r j).mp e
    have hh := (w.hidden_eq a r).mpr ⟨j,h.symm⟩
    simp [hide,output,hh]

def ordinary (rs : List (Read Half)) := rs.filter (fun r => !(w.hidden a r))
theorem ordinary_iff (rs : List (Read Half)) (r : Read Half) :
    r ∈ w.ordinary a rs ↔ r ∈ rs ∧ ∀ j, w.addr a j ≠ r := by
  simp [ordinary,hidden]

variable [Fintype K] [DecidableEq K]
open Finset

omit [DecidableEq K] in
theorem layout (fixed : Read Half → Label) (rs : List (Read Half))
    (nd : rs.Nodup) (covers : ∀ j, w.addr a j ∈ rs) :
    (rs.map (w.tag a fixed)).Perm
      (((w.ordinary a rs).map fixed).map Sum.inl ++ (univ : Finset (K × Coord)).toList.map Sum.inr) := by
  have p : rs.Perm (w.ordinary a rs ++ (univ : Finset (K × Coord)).toList.map (w.addr a)) := by
    apply (List.perm_ext_iff_of_nodup nd ((nd.filter _).append
      ((Finset.nodup_toList univ).map (w.inj a)) ?_)).mpr
    · intro r
      rw [List.mem_append,←ordinary,w.ordinary_iff]
      simp only [List.mem_map,mem_toList,mem_univ,true_and]
      constructor
      · intro h
        by_cases e : ∃ j, w.addr a j = r
        · exact .inr e
        · exact .inl ⟨h,not_exists.mp e⟩
      · rintro (⟨h,_⟩ | ⟨j,rfl⟩)
        · exact h
        · exact covers j
    · intro r hr hm
      obtain ⟨j,_,e⟩ := List.mem_map.mp hm
      exact ((w.ordinary_iff a rs r).mp hr).2 j e
  have q := p.map (w.tag a fixed)
  rw [List.map_append,List.map_map] at q
  rw [List.map_map]
  refine q.trans (List.Perm.of_eq (congrArg₂ List.append ?_ ?_))
  · apply List.map_congr_left
    exact fun r hr => w.unmarked a fixed ((w.ordinary_iff a rs r).mp hr).2
  · exact List.map_congr_left fun j _ => w.marked a fixed j

theorem cost (x : K × Coord → Label) (table : Cell → Answer)
    (matchAt : ∀ r ∈ ((w.build a u).trace x).2,
      label (table ((w.build a u).cell x r)) = evalTag x (w.tag a u.fixed r))
    (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace x).2) :
    (w.build a u).charge x table (w.hidden a) =
      prior x * (((w.ordinary a ((w.build a u).trace x).2).map u.fixed).map mass).prod := by
  apply Prefix.factor _ x table _ (w.tag a u.fixed) _ matchAt
    (fun r _ => w.visibleAt a u x r)
  apply w.layout a u.fixed _ _ covers
  exact List.Nodup.of_map _ (once _ _ _ _ _ _ (by simp))

#print axioms cost


omit [Fintype K] [DecidableEq K] in
def examined : Output K → Prop
  | .nonce k b c i | .q k b c _ i => i ∈ side ((a k).low b) c
  | .h k b _ p | .pair k b p => p ∈ ((a k).low b).examined

omit [Fintype K] [DecidableEq K] in
theorem chosen_examined (j : K × Coord) : examined a (chosen a j) := by
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · simp only [chosen]
    split <;> exact (a k).quarter_mem ((a k).half_mem (a k).win b) c
  · simp only [chosen]
    split <;> exact (a k).half_mem (a k).win b

theorem examined_cost (x : K × Coord → Label) (table : Cell → Answer)
    (matchAt : ∀ r ∈ ((w.build a u).trace x).2,
      label (table ((w.build a u).cell x r)) = evalTag x (w.tag a u.fixed r))
    (seen : ∀ p, examined a p → w.read p ∈ ((w.build a u).trace x).2) :
    (w.build a u).charge x table (w.hidden a) =
      prior x * (((w.ordinary a ((w.build a u).trace x).2).map u.fixed).map mass).prod :=
  w.cost a u x table matchAt (fun j => seen _ (chosen_examined a j))

omit [Fintype K] [DecidableEq K] in
theorem pair_input (x : K × Coord → Label) (k : K) (b c : Bool) {p}
    (hp : p ∈ ((a k).low b).examined) :
    value x ((w.build a u).fields (.child (w.pos k) (w.hi k b) c)) (tok (pick p c)) =
    if pick p c = pick (pick (a k).chosen b) c then x (k,.inl (b,c,0))
    else ((a k).quarters b c).atDegree 0 (pick p c) := by
  change value x (w.fields a u.fallback (w.field (.pair k b c))) _ = _
  rw [fields_eq]
  exact child_val a x k b c hp

omit [Fintype K] [DecidableEq K] in
theorem root_input (x : K × Coord → Label) (k : K) (b : Bool) (p : Half) :
    value x ((w.build a u).fields (.top (w.pos k) (w.owner k) b)) p =
      ((a k).halves b).atDegree 0 p := by
  change value x (w.fields a u.fallback (w.field (.top k b))) _ = _
  rw [fields_eq]
  rfl

#print axioms examined_cost
#print axioms pair_input
end Layout
end
end Uniform2754.Menu.Transport.QueueSite
