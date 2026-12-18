import Uniform2754ImagesPieces
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000

def identityC (X : Type) : Codec X X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def resize {n m : Nat} (e : n = m) : Codec (Fin n) (Fin m) := by subst m;exact identityC _
def relist {r s : List Nat} (e : r = s) : Codec (Digits r) (Digits s) := by subst s;exact identityC _

def lowCode : Codec Prefix (Digits front) :=
  (prefixParts.thenDo ((common (2^120) 133).pair (identityC _))).thenDo
    ((concat _ prefixFields).thenDo (relist (by unfold front prefixFields; simp only [List.append_assoc])))

def highCode : Codec Suffix (Digits tail) :=
  let last := ((common 131 132).pair (common 131 36)).thenDo (concat _ _)
  (suffixParts.thenDo ((identityC _).pair last)).thenDo
    ((concat suffixFields _).thenDo (relist (by decide +kernel)))

def parts : Codec (Prefix × Suffix) (Digits fields) :=
  (lowCode.pair highCode).thenDo (concat front tail)

def combine (a b : Nat) : Codec (Fin a × Fin b) (Fin (a*b)) :=
  let c : Codec (Fin a × Fin b) (Digits [a,b]) :=
    ⟨fun p => (p.1,p.2,()),fun p => (p.1,p.2.1),fun _ => rfl,fun _ => rfl⟩
  (c.thenDo (number _)).thenDo (resize (by simp))

abbrev Mid := Fin (2^128) × Fin 16 × Fin 2
def midCode : Codec Bits Mid :=
  let m : Codec Mid (Fin (2^128*(16*2))) :=
    ((identityC _).pair (combine 16 2)).thenDo (combine _ _)
  (((common 2 133).thenDo (number _)).thenDo
    (resize (show (List.replicate 133 2).prod = 2^128*(16*2) by decide +kernel))).thenDo m.flip
#print axioms parts
#print axioms midCode
end Alias29.U2754.Images.Format
