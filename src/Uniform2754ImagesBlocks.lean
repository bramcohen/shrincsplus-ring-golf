import Uniform2754ImagesBytes
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option exponentiation.threshold 24000

structure Codec (X Y : Type) where
  put : X → Y
  get : Y → X
  read : ∀ x, get (put x) = x
  write : ∀ y, put (get y) = y

variable {X Y Z : Type}
def Codec.thenDo (a : Codec X Y) (b : Codec Y Z) : Codec X Z :=
  ⟨fun x => b.put (a.put x),fun z => a.get (b.get z),
    fun x => by rw [b.read,a.read],fun z => by rw [a.write,b.write]⟩

def Codec.flip (a : Codec X Y) : Codec Y X := ⟨a.get,a.put,a.write,a.read⟩

def Codec.pair {W : Type} (a : Codec X Y) (b : Codec Z W) : Codec (X × Z) (Y × W) :=
  ⟨fun x => (a.put x.1,b.put x.2),fun z => (a.get z.1,b.get z.2),
   fun x => by simp only [a.read,b.read],fun z => by simp only [a.write,b.write]⟩

def number (rs : List Nat) : Codec (Digits rs) (Fin rs.prod) :=
  ⟨fun d => ⟨join rs d,fits rs d⟩,split rs,inverse rs,fun x => Fin.ext (exactValue rs x)⟩

def concat : (rs ss : List Nat) → Codec (Digits rs × Digits ss) (Digits (rs ++ ss))
  | [],_ => ⟨fun x => x.2,fun y => ((),y),fun ⟨(),_⟩ => rfl,fun _ => rfl⟩
  | r::rs,ss =>
    let f := concat rs ss
    ⟨fun x => (x.1.1,f.put (x.1.2,x.2)),
     fun y => ((y.1,(f.get y.2).1),(f.get y.2).2),
     fun x => by simp only [f.read];rfl,
     fun y => by simp only [f.write];rfl⟩

def common (r : Nat) : (n : Nat) → Codec (Fin n → Fin r) (Digits (List.replicate n r))
  | 0 => ⟨fun _ => (),fun _ i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | n+1 =>
    let f := common r n
    ⟨fun x => (x 0,f.put (fun i => x i.succ)),
     fun y i => Fin.cases y.1 (f.get y.2) i,
     fun x => by
       funext i
       cases i using Fin.cases with
       | zero => rfl
       | succ i => simp only [f.read,Fin.cases_succ],
     fun y => by simp only [Fin.cases_zero,Fin.cases_succ,f.write];rfl⟩
#print axioms common
#print axioms concat
end Alias29.U2754.Images.Format
