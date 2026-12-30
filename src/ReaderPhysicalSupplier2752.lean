import Uniform2752ReaderCandidates

/-! ReaderPhysicalSupplier2752.md, slot projection of a retained cache. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (widen)
open Physical (Slot packed)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def VariableSlot (s : Slot) : Prop :=
  s.row < 2 ∧ s.site < 256 ∧ s.degree < 8 ∧ (s.row = 0 → 0 < s.degree)

abbrev Var := Option {s : Slot // VariableSlot s}

structure Cache where
  success : P → Prop
  labels : Slot → List Lab
  chosen : Slot → Option Lab
  unary : (s : Slot) → List {a : Lab // a ∈ labels s}
  binary : (s t : Slot) → List ({a : Lab // a ∈ labels s} × {b : Lab // b ∈ labels t})
  readOne : Slot → Lab → BitVec 256
  readPair : Slot → Slot → Lab → Lab → BitVec 256

namespace Cache
variable (c : Cache)

abbrev Idx (s : Slot) := {a : Lab // a ∈ c.labels s}

def active (p : P) : Prop :=
  c.success p ∧ ∀ s : Slot, s.p = widen (packed p) → VariableSlot s → (c.labels s).Nodup

def live (s : Slot) : Prop := ∃ p, s.p = widen (packed p) ∧ c.active p

def valid (s : Slot) : Prop :=
  c.live s ∧ ∃ a, c.chosen s = some a ∧ a ∈ c.labels s

def selected (s : Slot) : Option Var :=
  if h : VariableSlot s then
    if c.valid s then some (some ⟨s,h⟩) else none
  else none

def value : Var → Lab
  | none => 0
  | some s => if c.valid s.val then (c.chosen s.val).getD 0 else 0

def excluded : Var → Set Lab
  | none => ∅
  | some s => {a | c.valid s.val ∧ a ∈ c.labels s.val ∧ a ≠ c.value (some s)}

def source (s : Slot) (i : c.Idx s) : Src Var :=
  match c.selected s with
  | none => .fixed i.val
  | some j => if c.value j = i.val then .var j else .fixed i.val

theorem source_eq (s : Slot) (i : c.Idx s) :
    Physical.sourceLabel c.value (c.source s i) = i.val := by
  unfold source
  split
  · rfl
  · split
    · assumption
    · rfl

theorem variable_at (s : Slot) (i : c.Idx s) (j : Var)
    (h : c.source s i = .var j) : c.selected s = some j := by
  cases e : c.selected s with
  | none => simp [source,e] at h
  | some v =>
    simp only [source,e] at h
    split at h
    · cases h
      rfl
    · contradiction

theorem fixed_at (s : Slot) (i : c.Idx s) (j : Var) (a : Lab)
    (sel : c.selected s = some j) (h : c.source s i = .fixed a) :
    a ∈ c.excluded j := by
  simp only [source,sel] at h
  split at h
  · contradiction
  next ne =>
    cases h
    unfold selected at sel
    split at sel
    · split at sel
      next ok =>
        cases sel
        exact ⟨ok,i.property,Ne.symm ne⟩
      · contradiction
    · contradiction

def one (s : Slot) : List (c.Idx s × BitVec 256) :=
  (c.unary s).map fun i => (i,c.readOne s i.val)

def pair (s t : Slot) : List (c.Idx s × c.Idx t × BitVec 256) :=
  if (c.selected s).isSome ∧ (c.selected t).isSome then
    (c.binary s t).map fun x => (x.1,x.2,c.readPair s t x.1.val x.2.val)
  else []

def examined : Physical.Examined Var where
  dummy := none
  val := c.value
  E := c.excluded
  idx := c.Idx
  src := c.source
  selected := c.selected
  one := c.one
  pair := c.pair
  variable_at := c.variable_at
  fixed_at := c.fixed_at
  picked := by
    intro s t i k w h
    unfold pair at h
    split at h
    · assumption
    · simp at h
  avoids := by
    intro j
    cases j with
    | none => simp [excluded]
    | some s =>
      intro h
      change c.valid s.val ∧ _ ∧ c.value (some s) ≠ c.value (some s) at h
      exact h.2.2 rfl
  distinct := by
    intro s i j h
    rw [source_eq,source_eq] at h
    exact Subtype.ext h
  one_reply := by
    intro s i w u h g
    unfold one at h g
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    obtain ⟨b,_,f⟩ := List.mem_map.mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    rfl
  pair_reply := by
    intro s t i k w u h g
    unfold pair at h g
    split at h
    next ok =>
      rw [if_pos ok] at g
      obtain ⟨⟨a,b⟩,_,e⟩ := List.mem_map.mp h
      obtain ⟨⟨d,f⟩,_,m⟩ := List.mem_map.mp g
      simp only [Prod.mk.injEq] at e m
      obtain ⟨rfl,rfl,rfl⟩ := e
      obtain ⟨rfl,rfl,rfl⟩ := m
      rfl
    · simp at h

#print axioms source_eq
#print axioms variable_at
#print axioms fixed_at
#print axioms examined
end Cache
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
