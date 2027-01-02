import Uniform2754ImagesParts
namespace Alias29.U2754.Images.Format
set_option exponentiation.threshold 24000
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
variable {X Y Z W : Type}
def liftC (n : Nat) (f : Codec X Y) : Codec (Fin n → X) (Fin n → Y) :=
  ⟨fun x i => f.put (x i),fun y i => f.get (y i),
   fun x => funext fun _ => f.read _,fun y => funext fun _ => f.write _⟩
def zipC (n : Nat) (A B : Type) : Codec ((Fin n → A) × (Fin n → B)) (Fin n → A × B) :=
  ⟨fun x i => (x.1 i,x.2 i),fun y => (fun i => (y i).1,fun i => (y i).2),
    fun _ => rfl,fun _ => rfl⟩
def unconsC (n : Nat) (A : Type) : Codec (Fin (n+1) → A) (A × (Fin n → A)) :=
  ⟨fun x => (x 0,fun i => x i.succ),fun y i => Fin.cases y.1 y.2 i,
    fun x => by funext i;cases i using Fin.cases <;> rfl,fun _ => rfl⟩
def weave (A B C D : Type) : Codec ((A × B) × (C × D)) ((A × C) × (B × D)) :=
  ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun y => ((y.1.1,y.2.1),(y.1.2,y.2.2)),
    fun _ => rfl,fun _ => rfl⟩

abbrev NodeCode (r : Nat) := Fin (2^120*2*r)
abbrev Nodes := NodeCode 135 × (Fin 132 → NodeCode 131)
def nodeCode : Codec ((Low × Bits) × High) Nodes :=
  let lower := ((zipC 133 _ _).thenDo (liftC 133 (combine (2^120) 2))).thenDo (unconsC 132 _)
  let others := (zipC 132 _ _).thenDo (liftC 132 (combine (2^120*2) 131))
  (((lower.pair (identityC High)).thenDo (weave _ _ _ _))).thenDo
    ((combine (2^120*2) 135).pair others)

abbrev Residue (r : Nat) := Fin (2^104*r)
abbrev Residues := Residue 79 × Residue 78 × Residue 79 × Residue 78
def distribute {A B C D : Type} (a : Codec X A) (b : Codec Y B)
    (c : Codec Z C) (d : Codec W D) : Codec (X × Y × Z × W) (A × B × C × D) :=
  a.pair (b.pair (c.pair d))

def remCode : Codec (RemLow × Remainders) Residues :=
  let f : Codec (RemLow × Remainders)
      ((Fin (2^104) × Fin 79) × (Fin (2^104) × Fin 78) ×
       (Fin (2^104) × Fin 79) × (Fin (2^104) × Fin 78)) :=
    ⟨fun x => ((x.1 0,x.2.1),(x.1 1,x.2.2.1),(x.1 2,x.2.2.2.1),(x.1 3,x.2.2.2.2)),
     fun y => ((fun i => if i = 0 then y.1.1 else if i = 1 then y.2.1.1 else
        if i = 2 then y.2.2.1.1 else y.2.2.2.1),y.1.2,y.2.1.2,y.2.2.1.2,y.2.2.2.2),
     fun x => by
       refine Prod.ext (funext fun i => ?_) rfl
       have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
       rcases this with rfl|rfl|rfl|rfl <;> rfl,
     fun _ => rfl⟩
  f.thenDo (distribute (combine _ _) (combine _ _) (combine _ _) (combine _ _))
#print axioms nodeCode
#print axioms remCode
end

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
