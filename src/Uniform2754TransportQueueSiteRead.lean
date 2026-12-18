import Uniform2754TransportQueueSiteWire
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 2200000

variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
  (x : K × Coord → Menu.Label)

def form (v : Field → Half → Menu.Label) : Read Half → Read Menu.Label
  | .quarter p i n => .quarter p i n
  | .unary p j i d z => .unary p j i d (v (.step p j i d) z)
  | .half p i l r => .half p i (v (.child p i false) l) (v (.child p i true) r)
  | .owner p o l r => .owner p o (v (.top p o false) l) (v (.top p o true) r)

private theorem ring_eq {i j : Wire.Ring} : i.packet = j.packet ↔ i = j :=
  ⟨Wire.Ring.unique,congrArg _⟩
private theorem root_eq {i j : Wire.Root} : i.packet = j.packet ↔ i = j :=
  ⟨Wire.Root.unique,congrArg _⟩

theorem form_eq {base v} {r s : Read Half} (h : packet base v r = packet base v s) :
    form v r = form v s := by
  cases r <;> cases s <;>
    simp only [packet,ring_eq,root_eq,Wire.separate,Ne.symm (Wire.separate _ _),
      Wire.quarter,Wire.unary,Wire.half,Wire.Ring.mk.injEq,Wire.Root.mk.injEq,encode_eq,
      Fin.mk.injEq] at h <;> simp [form] <;> first | contradiction | grind

def operand (f : Field) := value x ((w.build a u).fields f)

theorem q_input (k : K) (b c : Bool) (d : Fin 7) :
    w.operand a u x (.step (w.pos k) 1 (w.qi k b c) d) =
      value x (quarter a k b c ⟨d.val+1, by omega⟩) := by
  change value x (w.fields a u.fallback (w.field (.q k b c d))) = _
  rw [fields_eq]
  rfl
theorem h_input (k : K) (b : Bool) (d : Fin 7) :
    w.operand a u x (.step (w.pos k) 0 (w.hu k b) d) =
      value x (half a k b d) := by
  change value x (w.fields a u.fallback (w.field (.h k b d))) = _
  rw [fields_eq]
  rfl
theorem c_input (k : K) (b c : Bool) :
    w.operand a u x (.child (w.pos k) (w.hi k b) c) =
      value x (quarter a k b c 0) := by
  change value x (w.fields a u.fallback (w.field (.pair k b c))) = _
  rw [fields_eq]
  rfl

variable {a x}
theorem q_distinct (hx : ∀ j, (marks a j).ok (x j))
    {k b c d i j} (hi : i ∈ side ((a k).low b) c)
    (hj : j ∈ side ((a k).low b) c)
    (e : value x (quarter a k b c d) (tok i) = value x (quarter a k b c d) (tok j)) : i=j := by
  have q : slot ((a k).q b c) i = slot ((a k).q b c) j := hx (k,.inl (b,c,d)) e
  have h := congrArg Subtype.val q
  rwa [slot_val _ (List.mem_toFinset.mpr hi),slot_val _ (List.mem_toFinset.mpr hj)] at h

theorem h_distinct (hx : ∀ j, (marks a j).ok (x j))
    {k b d i j} (hi : i ∈ ((a k).low b).examined)
    (hj : j ∈ ((a k).low b).examined)
    (e : value x (half a k b d) i = value x (half a k b d) j) : i=j := by
  have q : slot ((a k).h b) i = slot ((a k).h b) j := hx (k,.inr (b,d)) e
  have h := congrArg Subtype.val q
  rwa [slot_val _ (List.mem_toFinset.mpr hi),slot_val _ (List.mem_toFinset.mpr hj)] at h

theorem no_alias (hx : ∀ j, (marks a j).ok (x j)) {p q : Output K}
    (hp : examined a p) (hq : examined a q)
    (h : (w.build a u).keys x (w.read p) = (w.build a u).keys x (w.read q)) : p=q := by
  have e : form (w.operand a u x) (w.read p) = form (w.operand a u x) (w.read q) :=
    form_eq (base:=u.base x) h
  cases p <;> cases q <;> simp [form,read,q_input,h_input,c_input] at e
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
    rw [e.2.2]
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
    obtain ⟨rfl,e'⟩ := e.2.2
    rw [q_distinct hx hp hq e']
  · obtain ⟨rfl,rfl⟩ := w.uinj e.1 e.2.1
    obtain ⟨rfl,e'⟩ := e.2.2
    rw [h_distinct hx hp hq e']
  · obtain ⟨rfl,rfl⟩ := w.hinj e.1 e.2.1
    rename_i k b p q
    have l := q_distinct hx ((a k).quarter_mem hp false) ((a k).quarter_mem hq false) e.2.2.1
    have r := q_distinct hx ((a k).quarter_mem hp true) ((a k).quarter_mem hq true) e.2.2.2
    rw [show p=q from Prod.ext l r]
#print axioms no_alias

/-- The owner of a private call, leaving owner-root calls outside the private menu. -/
def ownerSlot {I : Type} : Read I → Option (Position × ℕ)
  | .quarter p i _ => some (p,i.val / 4)
  | .unary p j i _ _ => some (p, if j = 1 then i.val / 4 else i.val / 2)
  | .half p i _ _ => some (p,i.val / 2)
  | .owner .. => none

theorem same_slot {base v} {r s : Read Half} (h : packet base v r = packet base v s) :
    ownerSlot r = ownerSlot s := by
  have he (t : Read Half) : ownerSlot (form v t) = ownerSlot t := by cases t <;> rfl
  rw [←he r,←he s,form_eq h]

theorem belongs (o : Output K) :
    ∃ k, ownerSlot (w.read o) = some (w.pos k, (w.owner k).val) := by
  have bt (b : Bool) : b.toNat < 2 := by cases b <;> decide
  cases o with
  | nonce k b c i | q k b c _ i =>
    exact ⟨k,by simp [ownerSlot,read,qi,hi]; have := bt b; have := bt c; omega⟩
  | pair k b p | h k b _ p =>
    exact ⟨k,by simp [ownerSlot,read,hu,hi]; have := bt b; omega⟩

def legitimate (a : K → Accepted) (r : Read Half) : Prop :=
  (∃ o, examined a o ∧ r = w.read o) ∨
    (∀ k, ownerSlot r ≠ some (w.pos k,(w.owner k).val))

theorem isolated (hx : ∀ j, (marks a j).ok (x j)) {p : Output K}
    (hp : examined a p) {r : Read Half} (hr : w.legitimate a r)
    (h : (w.build a u).keys x (w.read p) = (w.build a u).keys x r) :
    w.read p = r := by
  rcases hr with ⟨q,hq,rfl⟩ | out
  · rw [w.no_alias u hx hp hq h]
  · obtain ⟨k,hk⟩ := w.belongs p
    exact False.elim (out k ((same_slot h).symm.trans hk))

section Requested
variable {I : Type} (c : Control I S) (key : I → ℕ) (v : I → Option Menu.Label)

/-- Includes repeated requests, even if the answer was already in the memo. -/
def asked : ℕ → S → List I → List I
  | 0, _, _ => []
  | n+1, s, xs =>
    match c.next s with
    | none => []
    | some i =>
      let old := lookup key i xs
      i :: asked n (c.advance s i old (v (old.getD i)))
        (if old.isSome then xs else xs ++ [i])

theorem logs (i : I) (n : ℕ) (s : S) (xs : List I)
    (h : i ∈ xs ∨ i ∈ asked c key v n s xs)
    (unique : ∀ j ∈ xs ++ asked c key v n s xs, key i = key j → i=j) :
    i ∈ (run c key v n s xs).2 := by
  induction n generalizing s xs with
  | zero => simpa [asked,run] using h
  | succ n ih =>
    cases e : c.next s with
    | none => simpa [asked,run,e] using h
    | some j =>
      simp only [asked,e,List.mem_cons] at h
      simp only [asked,e,List.mem_append,List.mem_cons] at unique
      rw [run]
      simp only [e]
      apply ih
      · rcases h with hi | eq | hr
        · left
          split
          · exact hi
          · exact List.mem_append_left _ hi
        · subst j
          left
          split
          · rename_i hold
            obtain ⟨k,hk,he⟩ := List.mem_map.mp ((lookup_mem _ _ _).mp hold)
            exact (unique k (.inl hk) he.symm).symm ▸ hk
          · simp
        · exact .inr hr
      · intro k hk
        apply unique k
        rw [List.mem_append] at hk
        rcases hk with hm | hm
        · split at hm
          · exact .inl hm
          · simp only [List.mem_append,List.mem_singleton] at hm
            exact hm.imp_right Or.inl
        · exact .inr (.inr hm)
end Requested

variable (a x)
def requests := asked u.ctrl ((w.build a u).keys x) ((w.build a u).visible x)
  u.fuel u.start []

theorem checked_cost [Fintype K] [DecidableEq K] (hx : ∀ j, (marks a j).ok (x j))
    (table : Cell → Answer)
    (matchAt : ∀ r ∈ ((w.build a u).trace x).2,
      label (table ((w.build a u).cell x r)) = evalTag x (w.tag a u.fixed r))
    (valid : ∀ r ∈ w.requests a u x, w.legitimate a r)
    (askedAll : ∀ p, examined a p → w.read p ∈ w.requests a u x) :
    (w.build a u).charge x table (w.hidden a) =
      prior x * (((w.ordinary a ((w.build a u).trace x).2).map u.fixed).map mass).prod := by
  apply w.examined_cost a u x table matchAt
  intro p hp
  apply logs u.ctrl ((w.build a u).keys x) ((w.build a u).visible x) _ u.fuel u.start []
    (Or.inr (askedAll p hp))
  intro j hj
  rw [List.nil_append] at hj
  exact w.isolated u hx hp (valid j hj)

#print axioms checked_cost
end
end Uniform2754.Menu.Transport.QueueSite.Layout
