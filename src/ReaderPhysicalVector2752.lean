import ReaderPhysicalCovered2752
import Uniform2752NonceVectorSource

/-! ReaderPhysicalVector2752.md. Read both projections of one witness. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (widen)
open Physical (packed Slot position_inj)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

namespace Count.Vectors
variable {p : P} (L : Vectors)

def observedPair (keep : Reading p → Prop) (s : Slot) : List Lab × Option Lab :=
  if e : ∃ a, keep a then
    let a := e.choose
    (a.2.2.block True a.2.2.pick).observe a.2.1 s
  else ([],none)

def chosen (s : Slot) : Option Lab :=
  if e : ∃ z : P, s.p = widen (packed z) then
    (observedPair (L.matchesAt e.choose) s).2
  else none

theorem chosenAt (s : Slot) (pos : s.p = widen (packed p)) :
    L.chosen s = (observedPair (L.matchesAt p) s).2 := by
  have e : ∃ z : P, s.p = widen (packed z) := ⟨p,pos⟩
  have eq : e.choose = p := position_inj (e.choose_spec.symm.trans pos)
  rw [chosen,dif_pos e,eq]

theorem observedFst (p : P) (s : Slot) :
    (observedPair (L.matchesAt p) s).1 = L.observe p s := by
  by_cases yes : L.success p
  · have ex : ∃ a, L.matchesAt p a := yes
    rw [observedPair,dif_pos ex,observe,dif_pos yes]
    dsimp only
    unfold Block.observe
    cases Block.decode p s <;> rfl
  · have no : ¬ ∃ a, L.matchesAt p a := yes
    rw [observedPair,dif_neg no,observe,dif_neg yes]

theorem chosenMem {s : Slot} {c : Block.Column p} (yes : L.success p)
    (pos : s.p = widen (packed p)) (dec : Block.decode p s = some c) :
    ∃ x, L.chosen s = some x ∧ x ∈ L.lookup s := by
  have ex : ∃ a, L.matchesAt p a := yes
  let a : Reading p := ex.choose
  let b := a.2.2.block True a.2.2.pick
  have real : a.2.2.Realized a.1 a.2.1 := ex.choose_spec.1
  obtain ⟨i,eq,hi,_⟩ := a.2.2.selectedRank real c.owner c.sector
  have mem : i ∈ b.live c.owner c.sector := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have pick : b.chosen c.owner c.sector = some i := eq
  rw [chosenAt L s pos,lookupAt L p s pos,← observedFst,observedPair,dif_pos ex]
  change ∃ x, (b.observe a.2.1 s).2 = some x ∧ x ∈ (b.observe a.2.1 s).1
  rw [Block.observe,dec]
  refine ⟨(b.fill c.owner c.sector i).label a.2.1 (7-c.step.val),?_,?_⟩
  · change b.selected a.2.1 c.owner c.sector c.step = _
    simp [Block.selected,pick,mem]
  · exact List.mem_map.mpr ⟨i,Finset.mem_toList.mpr mem,rfl⟩

theorem matchesEq {M : Vectors} (eq : L p = M p) :
    L.matchesAt p = M.matchesAt p := by
  funext a
  unfold matchesAt
  rw [eq]

#print axioms chosenAt
#print axioms observedFst
#print axioms chosenMem
#print axioms matchesEq
end Count.Vectors

namespace Installed
open Count (Vectors)
structure VectorReads (L : Vectors) where
  unary : (s : Slot) → List {a : Lab // a ∈ L.lookup s}
  binary : (s t : Slot) → List ({a : Lab // a ∈ L.lookup s} ×
    {a : Lab // a ∈ L.lookup t})
  readOne : Slot → Lab → BitVec 256
  readPair : Slot → Slot → Lab → Lab → BitVec 256

namespace VectorReads
variable {L M : Vectors} {p : P} {h k : Supplier.Hide}
    (u : VectorReads L) (v : VectorReads M)

def requests : VectorRequests L where
  chosen := L.chosen
  unary := u.unary
  binary := u.binary
  readOne := u.readOne
  readPair := u.readPair

theorem agreesOf (ok : L.success p ↔ M.success p)
    (labels : ∀ s : Slot, s.p = widen (packed p) → L.lookup s = M.lookup s)
    (pick : ∀ s : Slot, s.p = widen (packed p) → L.chosen s = M.chosen s)
    (hid : ∀ s : Slot, s.p = widen (packed p) → ∀ es, h es s ↔ k es s) :
    Supplier.Agrees p u.requests.cache v.requests.cache h k :=
  ⟨ok,labels,pick,hid⟩

theorem agrees (eq : L p = M p)
    (hid : ∀ s : Slot, s.p = widen (packed p) → ∀ es, h es s ↔ k es s) :
    Supplier.Agrees p u.requests.cache v.requests.cache h k := by
  have same := L.matchesEq eq
  refine u.agreesOf v ?_ ?_ ?_ hid
  · unfold Count.Vectors.success
    rw [same]
  · intro s pos
    rw [L.lookupAt p s pos,M.lookupAt p s pos,← L.observedFst,← M.observedFst,same]
  · intro s pos
    rw [L.chosenAt s pos,M.chosenAt s pos,same]

#print axioms agreesOf
#print axioms agrees
end VectorReads
end Installed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
