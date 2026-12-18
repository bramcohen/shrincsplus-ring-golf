import Uniform2754ImagesNodes
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000

structure Sig where
  salt : Fin (2^88*16)
  nonces : Nonces
  top : Fin (2^80*557)
  rem : Residues
  nodes : Nodes
  hi : Side
  stream : Fin (2^4112)

abbrev Grouped := (Fin (2^88) × Fin 16) × (Fin (2^80) × Fin 557) ×
  (RemLow × Remainders) × ((Low × Bits) × High) × Nonces × Side × Fin (2^4112)
attribute [local irreducible] midCode nodeCode remCode combine parts fields octets
def groupFields : Codec (Prefix × Suffix) Grouped where
  put x :=
    let (p,q) := x
    ((p.salt,p.saltHi),(p.top,q.top),(p.rem,q.rem),
      ((p.lo,midCode.get (p.last,p.extra,q.bit)),q.hi),q.trials,q.side,p.stream)
  get x :=
    let ((s,h),(t,u),(r,c),((l,b),a),n,y,z) := x
    let m := midCode.put b
    (⟨l,z,h,m.2.1,r,t,s,m.1⟩,⟨n,u,c,m.2.2,a,y⟩)
  read x := by simp only [midCode.write]
  write x := by simp only [midCode.read]

def saltCode := combine (2^88) 16
def topCode := combine (2^80) 557
def valueFields : Codec Grouped Sig where
  put x :=
    let (s,t,r,n,a,b,c) := x
    ⟨saltCode.put s,a,topCode.put t,remCode.put r,nodeCode.put n,b,c⟩
  get x := (saltCode.get x.salt,topCode.get x.top,remCode.get x.rem,nodeCode.get x.nodes,
    x.nonces,x.hi,x.stream)
  read _ := by simp only [saltCode.read,topCode.read,remCode.read,nodeCode.read]
  write _ := by simp only [saltCode.write,topCode.write,remCode.write,nodeCode.write]

def wire : Codec Sig (Digits fields) := (groupFields.thenDo valueFields).flip.thenDo parts
attribute [local irreducible] wire
def serialize (s : Sig) := encode (wire.put s)
def parse (x : Digits octets) := (decode x).map wire.get
theorem recover (s : Sig) : parse (serialize s) = some s := by
  simp only [parse,serialize,parsed,Option.map_some,wire.read]
theorem unique (x : Digits octets) (s : Sig) : parse x = some s ↔ serialize s = x := by
  constructor
  · unfold parse
    cases e : decode x with
    | none => simp
    | some y =>
      intro a
      have b : wire.get y = s := Option.some.inj a
      rw [←b,serialize,wire.write]
      exact (canonical x y).mp e
  · rintro rfl;exact recover _
theorem invalid (x : Digits octets) : parse x = none ↔ fields.prod ≤ join octets x := by
  rw [←rejected,parse]
  cases decode x <;> simp
#print axioms recover
#print axioms unique
#print axioms invalid
end Alias29.U2754.Images.Format
