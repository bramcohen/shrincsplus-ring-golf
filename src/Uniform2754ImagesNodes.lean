import Uniform2754ImagesParts
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 24000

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
end Alias29.U2754.Images.Format
