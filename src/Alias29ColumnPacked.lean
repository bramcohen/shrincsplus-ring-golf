import Alias29ColumnStream
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alt131.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option exponentiation.threshold 10000

def unpackSalt (bs : List (Fin 256)) : Salt :=
  match unpack bs with
  | some f => (f.r:Salt)
  | none => 0

def octets (s : Sig) : List (Fin 256) := (ShrincsGolf.bytes s).map BitVec.toFin
def signatureSalt (s : Sig) := unpackSalt (octets s)

theorem sig_ok (s : Sig) (f : Fields) (g : _root_.Alias29.Wire.Good f) (e : octets s = pack f) :
    signatureSalt s = (f.r:Salt) := by
  rw [signatureSalt,e,unpackSalt,(_root_.Alias29.Wire.forward g).2]

theorem sig_top (s : Sig) (f : Fields) (g : _root_.Alias29.Wire.Good f) {x y : Nat} (h : ℕ)
    (hx : x < Alt131.radix) (hy : y < Alt131.radix) (low : x%524288 = y%524288)
    (e : octets s = pack (insertTop f x)) : signatureSalt s = (f.r:Salt) := by
  rw [signatureSalt,e,unpackSalt,(_root_.Alias29.Wire.top_forward g h hx hy low).2.1]
  rfl

theorem message_eq (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word)
    (s : Sig) (h : signatureSalt s = start a + (i.toNat : Salt)) :
    msg (signatureSalt s) m = Startup.stream (initialState candidate .sign (sk,m)) a i :=
  (congrArg (fun r => msg r m) h).trans (stream sk m a i).symm
#print axioms message_eq
end
end Short2755.Primary.RootGame.Alias29.External.Projection
