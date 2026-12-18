import Alias29ColumnSplit
import Alias29ColumnPacked
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf.Riscv RiscvZkvm.Rv64
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 1600
set_option exponentiation.threshold 10000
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
