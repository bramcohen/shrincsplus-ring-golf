import ReaderPhysicalFills2752
import ReaderPhysicalLocal2752
import Uniform2752NonceExtract
import Uniform2752NonceMachineFill

/-! ReaderPhysicalBlock2752.md, enumerate live ranks before reading the labels. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (widen)
open Physical (packed Slot position_inj)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

structure Block (p : P) where
  success : Prop
  live : (o : Owner p) → (t : Fin 6) → Finset (Rank p t)
  fill : (o : Owner p) → (t : Fin 6) → Rank p t → Fill
  chosen : (o : Owner p) → (t : Fin 6) → Option (Rank p t)

namespace Block
variable {p : P} (b : Block p) (q : Hash)

def values (o : Owner p) (t : Fin 6) (d : Fin 8) : List Lab :=
  (b.live o t).toList.map fun i => (b.fill o t i).label q (7-d.val)

def selected (o : Owner p) (t : Fin 6) (d : Fin 8) : Option Lab := do
  let i ← b.chosen o t
  if i ∈ b.live o t then some ((b.fill o t i).label q (7-d.val)) else none

structure Column (p : P) where
  owner : Owner p
  sector : Fin 6
  step : Fin 8

def decode (p : P) (s : Slot) : Option (Column p) :=
  if Installed.Supplier.VariableSlot s then
    let n := if s.row = 0 then 2 else 4
    if ho : s.site / n < (width p).owners then
      let t := if s.row = 0 then s.site % 2 else 2 + s.site % 4
      some ⟨⟨_,ho⟩,⟨t,by unfold t; split <;> omega⟩,⟨7-s.degree,by omega⟩⟩
    else none
  else none

def observe (s : Slot) : List Lab × Option Lab :=
  match decode p s with
  | none => ([],none)
  | some x => (b.values q x.owner x.sector x.step,b.selected q x.owner x.sector x.step)

variable (blocks : ∀ p, Block p)

def lookup (s : Slot) : List Lab × Option Lab :=
  if h : ∃ z : P, s.p = widen (packed z) then
    (blocks h.choose).observe q s
  else ([],none)

theorem lookup_at (s : Slot) (hp : s.p = widen (packed p)) :
    lookup q blocks s = (blocks p).observe q s := by
  have h : ∃ z : P, s.p = widen (packed z) := ⟨p,hp⟩
  have eq : h.choose = p := position_inj (h.choose_spec.symm.trans hp)
  rw [lookup,dif_pos h,eq]

structure Requests (q : Hash) (blocks : ∀ p, Block p) where
  unary : (s : Slot) → List {a : Lab // a ∈ (lookup q blocks s).1}
  binary : (s t : Slot) → List ({a : Lab // a ∈ (lookup q blocks s).1} ×
    {a : Lab // a ∈ (lookup q blocks t).1})
  readOne : Slot → Lab → BitVec 256
  readPair : Slot → Slot → Lab → Lab → BitVec 256

def cache (u : Requests q blocks) : Installed.Supplier.Cache where
  success z := (blocks z).success
  labels s := (lookup q blocks s).1
  chosen s := (lookup q blocks s).2
  unary := u.unary
  binary := u.binary
  readOne := u.readOne
  readPair := u.readPair

theorem labels_at (u : Requests q blocks) (s : Slot) (hp : s.p = widen (packed p)) :
    (cache q blocks u).labels s = [] ∨
      ∃ (o : Owner p) (t : Fin 6) (d : Fin 8),
        (cache q blocks u).labels s = (blocks p).values q o t d := by
  change (lookup q blocks s).1 = [] ∨ ∃ (o : Owner p) (t : Fin 6) (d : Fin 8),
    (lookup q blocks s).1 = (blocks p).values q o t d
  rw [lookup_at q blocks s hp,observe]
  cases decode p s with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x.owner,x.sector,x.step,rfl⟩

theorem agrees (u : Requests q blocks) {g : Hash} {other : ∀ z, Block z}
    (v : Requests g other) {h k : Installed.Supplier.Hide}
    (ok : (blocks p).success ↔ (other p).success)
    (vals : ∀ o t d, (blocks p).values q o t d = (other p).values g o t d)
    (sel : ∀ o t d, (blocks p).selected q o t d = (other p).selected g o t d)
    (hid : ∀ s : Slot, s.p = widen (packed p) → ∀ es, h es s ↔ k es s) :
    Installed.Supplier.Agrees p (cache q blocks u) (cache g other v) h k := by
  have eq (s : Slot) (hp : s.p = widen (packed p)) :
      lookup q blocks s = lookup g other s := by
    rw [lookup_at q blocks s hp,lookup_at g other s hp,observe,observe]
    cases decode p s with
    | none => rfl
    | some x => exact Prod.ext (vals _ _ _) (sel _ _ _)
  exact ⟨ok,fun s hp => congrArg Prod.fst (eq s hp),
    fun s hp => congrArg Prod.snd (eq s hp),hid⟩

#print axioms lookup_at
#print axioms cache
#print axioms labels_at
#print axioms agrees
end Block
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
