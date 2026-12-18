import Uniform2754ChainPrefixProofHeadLive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Head
set_option maxHeartbeats 200000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 500000
open _root_.Alias29.PairLite (series)


def segment (e : ℕ) (i : Bool) (R T m : ℕ) :=
  let a := 32*m+16*2025*R
  let coeff := if i then e*(e-1) * a^(e-2) * (1024*2025*(16*2025+a)) else 64*a^e
  coeff * series (8*m*R*T) (28-e)

def total (e : ℕ) (i : Bool) (R T : ℕ) :=
  let f := segment e i R T
  295*f 0 + 309*f 295 + 308*f 604 + 296*f 912 + 270*f 1208 +
  232*f 1478 + 180*f 1710 + 135*f 1890

def headPair (e : ℕ) (i : Bool) :=
  let X := total e i 1 1 + 1
  (X,total e i X (X^29))

def good (e : ℕ) (i : Bool) :=
  (fastBase 8 0 (28-e) false e 0 i i,fastStorage 8 0 (28-e) false e 0 i i) = headPair e i

instance (e : ℕ) (i : Bool) : Decidable (good e i) := by unfold good;infer_instance

theorem both : ∀ e : Fin 29, ∀ i, good e.val i := by decide +kernel
#print axioms both
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Head
