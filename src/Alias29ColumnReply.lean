import Alias29ColumnSplit
import Alias29ColumnStream
namespace Short2755.Primary.RootGame.Alias29.External.Projection
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
section
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alt131.Wire
open scoped Classical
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

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf.Riscv RiscvZkvm.Rv64
open scoped ENNReal
attribute [local irreducible] frame msg tab
theorem readOverlay {Q A X Y : Type} (read : Q → Option A) (g : Q → Y) (fib : A × X → Y)
    (T : A → X) (q : Q) {a : A} (e : read q = some a) :
    overlay read g fib T q = fib (a,T a) := by rw [overlay,e]
theorem otherOverlay {Q A X Y : Type} (read : Q → Option A) (g : Q → Y) (fib : A × X → Y)
    (T : A → X) (q : Q) (e : read q = none) :
    overlay read g fib T q = g q := by rw [overlay,e]
variable (g : Hash) (fib : FibTab) (T : DigTab)
theorem rawReply (q : Query) {key : Salt × Message} (e : frame q = some key) :
    mergeH g fib T q = fib (key,T key) :=
  readOverlay frame (fun p => g p) fib T q e
theorem otherReply (q : Query) (e : frame q = none) :
    mergeH g fib T q = g q :=
  otherOverlay frame (fun p => g p) fib T q e

variable (dec : BitVec 256 → Option Answer)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
include hf hT in
theorem atStream (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word) :
    dec (mergeH g fib T (Startup.stream (initialState candidate .sign (sk,m)) a i)) =
      T (start a + (i.toNat:Salt),m) :=
  (congrArg dec (rawReply g fib T _ (readStream sk m a i))).trans (dec_fib dec hf hT _ _)

include hf hT in
theorem atSubmit (v : Submit) :
    dec (mergeH g fib T (msg (signatureSalt v.signature) v.message)) =
      T (signatureSalt v.signature,v.message) :=
  (congrArg dec (rawReply g fib T _ (frame_msg _ _))).trans (dec_fib dec hf hT _ _)

def physicalEnv {S : Type} (tp : Coins)
    (sign : S → Message → Option (Salt × Answer) → Option Sig × S) : Env S where
  coins := tp
  frame := frame
  fiber s r m o := (fib ((r,m),o),s)
  other s q := (g q,s)
  signed := sign
  salt := signatureSalt
#print axioms atSubmit
#print axioms atStream
end
end Short2755.Primary.RootGame.Alias29.External.Projection
