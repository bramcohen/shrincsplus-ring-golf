import ReaderPhysicalVector2752

/-! ReaderPhysicalRequests2752.md. Ordered operands of a retained half. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Vectors
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (Ring widen unary half)
open Physical (packed Slot position_inj)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable (L : Vectors)

def answer (r : Ring) : BitVec 256 :=
  if e : ∃ p : P, r.p = widen (packed p) then
    if h : L.success e.choose then h.choose.2.1 (ringQuery r) else 0
  else 0

theorem answerAt {p : P} (r : Ring) (pos : r.p = widen (packed p)) (yes : L.success p) :
    L.answer r = yes.choose.2.1 (ringQuery r) := by
  have e : ∃ z : P, r.p = widen (packed z) := ⟨p,pos⟩
  have eq : e.choose = p := position_inj (e.choose_spec.symm.trans pos)
  rw [answer,dif_pos e,eq,dif_pos yes]

def readOne (s : Slot) (x : Lab) : BitVec 256 :=
  if ok : s.row < 2 ∧ s.site < 256 ∧ s.degree - 1 < 7 then
    L.answer (unary s.p ⟨_,ok.1⟩ ⟨_,ok.2.1⟩ ⟨_,ok.2.2⟩ x)
  else 0

def readPair (s _t : Slot) (x y : Lab) : BitVec 256 :=
  if ok : s.site / 2 < 128 then L.answer (half s.p ⟨_,ok⟩ x y) else 0

def linkedPair (s t : Slot) (x y : Lab) : Prop :=
  ∃ (p : P) (yes : L.success p) (o : Owner p) (u : Fin 6) (_ : u.val < 2) (i : Rank p u),
    let a : Reading p := yes.choose
    let f := a.2.2.readFill o u i
    s = ⟨widen (packed p),1,2*(2*o.val+u.val),0⟩ ∧
    t = ⟨widen (packed p),1,2*(2*o.val+u.val)+1,0⟩ ∧
    a.2.2.present o u i ∧ projectTriple f.left = x ∧ projectTriple f.right = y

def reads : Installed.VectorReads L where
  unary s := if 0 < s.degree then (L.lookup s).attach else []
  binary s t := ((L.lookup s).attach.product (L.lookup t).attach).filter fun a =>
    decide (L.linkedPair s t a.1.val a.2.val)
  readOne := L.readOne
  readPair := L.readPair

theorem unary_mem (s : Slot) (pos : 0 < s.degree) (x : {a : Lab // a ∈ L.lookup s}) :
    x ∈ L.reads.unary s := by
  simp [reads,pos]

theorem binary_iff (s t : Slot)
    (x : {a : Lab // a ∈ L.lookup s}) (y : {a : Lab // a ∈ L.lookup t}) :
    (x,y) ∈ L.reads.binary s t ↔ L.linkedPair s t x.val y.val := by
  simp [reads,List.mem_product]

theorem validAt {p : P} {s : Slot} {c : Block.Column p}
    (act : L.reads.requests.cache.active p)
    (pos : s.p = widen (packed p)) (dec : Block.decode p s = some c) :
    L.reads.requests.cache.valid s :=
  ⟨⟨p,pos,act⟩,L.chosenMem act.1 pos dec⟩

#print axioms answerAt
#print axioms unary_mem
#print axioms binary_iff
#print axioms validAt
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Vectors
