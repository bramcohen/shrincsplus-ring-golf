import Uniform2752ReaderPhysicalKinds

/-! ReaderPlacementDesign2752 §1 and ReaderPhysicalPlaces2752 §4.
Use only examined indices. A lookup key has no operands. Unary
requests read the next degree and half requests read the two
quarter zeros, in order. The format filter guards every lookup. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Uniform2754.Calls.Wire (Ring Position)
open Short2755.Primary.RootGame.FitsCert (P)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Slot where
  p : Position
  row : ℕ
  site : ℕ
  degree : ℕ

def nextSlot (r : Ring) : Slot := ⟨r.p, r.row.val, r.site.val, r.degree.val + 1⟩
def child (r : Ring) (b : Bool) : Slot := ⟨r.p, 1, 2*r.site.val + b.toNat, 0⟩

def sourceLabel {V : Type} (v : V → Lab) : Src V → Lab
  | .var j => v j
  | .fixed a => a

/-- Indices at one site and degree range only over the retained
visits. A request repeated at the same index has the same full reply. -/
structure Examined (V : Type) where
  dummy : V
  val : V → Lab
  E : V → Set Lab
  idx : Slot → Type
  src : (s : Slot) → idx s → Src V
  selected : Slot → Option V
  one : (s : Slot) → List (idx s × BitVec 256)
  pair : (s t : Slot) → List (idx s × idx t × BitVec 256)
  variable_at : ∀ s i j, src s i = .var j → selected s = some j
  fixed_at : ∀ s i j a, selected s = some j → src s i = .fixed a → a ∈ E j
  picked : ∀ s t i k w, (i,k,w) ∈ pair s t → (selected s).isSome ∧ (selected t).isSome
  avoids : ∀ j, val j ∉ E j
  distinct : ∀ s, Function.Injective (fun i => sourceLabel val (src s i))
  one_reply : ∀ s i w u, (i,w) ∈ one s → (i,u) ∈ one s → w = u
  pair_reply : ∀ s t i k w u, (i,k,w) ∈ pair s t → (i,k,u) ∈ pair s t → w = u

namespace Examined
variable {V : Type} (e : Examined V) (active : P → Prop)

def singles (s : Slot) :=
  (e.one s).map (fun x => ([e.src s x.1], x.2))

def pairs (s t : Slot) :=
  (e.pair s t).map (fun x => ([e.src s x.1, e.src t x.2.1], x.2.2))

def raw : MData V where
  kind := kind active
  val := e.val
  E := e.E
  selU r := e.selected (nextSlot r)
  sel r b := (e.selected (child r b)).getD e.dummy
  cands r := match kind active r with
    | .none => []
    | .unary => e.singles (nextSlot r)
    | .half => e.pairs (child r false) (child r true)

abbrev data := middleData active e.dummy (e.raw active)

theorem variable_selection : VarSel (e.data active) := by
  constructor
  · intro r c j h m hj
    change kind active r = .unary at h
    simp only [data, middleData, raw, h, singles, List.mem_map] at m
    obtain ⟨⟨i,w⟩,_,rfl⟩ := m
    simp only [List.mem_singleton] at hj
    simp only [data, middleData, raw, h]
    exact e.variable_at _ i j hj.symm
  · intro r c l u j h m eq
    change kind active r = .half at h
    simp only [data, middleData, raw, h, pairs, List.mem_map] at m
    obtain ⟨⟨i,k,w⟩,_,rfl⟩ := m
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp only [data, middleData, raw, h]
    constructor
    · intro hl
      rw [e.variable_at _ i j hl]; rfl
    · intro hu
      rw [e.variable_at _ k j hu]; rfl

theorem fixed_membership : FixedIn (e.data active) := by
  intro r c l u a h m eq
  change kind active r = .half at h
  simp only [data, middleData, raw, h, pairs, List.mem_map] at m
  obtain ⟨⟨i,k,w⟩,mem,rfl⟩ := m
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨sl,su⟩ := e.picked _ _ i k w mem
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp sl
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp su
  simp only [data, middleData, raw, h, hj, hb]
  exact ⟨e.fixed_at _ i j a hj, e.fixed_at _ k b a hb⟩

theorem avoid : ValOut (e.data active) := e.avoids

theorem value (x : Src V) : (e.data active).srcVal x = sourceLabel e.val x := by
  cases x <;> rfl

theorem unique : UniqueM (e.data active) := by
  intro r c d mc md hc hd
  have eq := hc.trans hd.symm
  cases h : kind active r with
  | none => simp [data, middleData, h] at mc
  | unary =>
    simp only [data, middleData, raw, h, singles, List.mem_map] at mc md
    obtain ⟨⟨i,w⟩,mi,rfl⟩ := mc
    obtain ⟨⟨j,u⟩,mj,rfl⟩ := md
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, value] at eq
    have ij := e.distinct _ eq
    subst j
    rw [e.one_reply _ i w u mi mj]
  | half =>
    simp only [data, middleData, raw, h, pairs, List.mem_map] at mc md
    obtain ⟨⟨i,k,w⟩,mi,rfl⟩ := mc
    obtain ⟨⟨j,l,u⟩,mj,rfl⟩ := md
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, value] at eq
    have ij := e.distinct _ eq.1
    have kl := e.distinct _ eq.2
    subst j l
    rw [e.pair_reply _ _ i k w u mi mj]

end Examined
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
