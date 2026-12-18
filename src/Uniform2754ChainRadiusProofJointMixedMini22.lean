import Uniform2754ChainRadiusProofJointMaster22
import Lean.Elab.Term
namespace RadiusMini.Mixed
open WarmMini RadiusMini.Trial RadiusMini.Card RadiusMini.Extended
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

def seed (s p y : Nat) (m : Fin 16) (j : Nat) :=
  add (s+p) fun u =>
    WarmCore.amount (WarmCore.Cube16B8.data (s+p) p y) (m.val*(s+p+1)+u) * 2048^u *
      (if u ≥ 6 then if j=0 then den*2048^(s+p-u) else 0
       else sleep u (s+p-u) (s+p-u) j)
def strip (s p y B : Nat) (m : Fin 16) :=
  add (22-(s+p)) fun j => seed s p y m j * B^j
def build (B s p D y γ : Nat) (m : Fin 16) :=
  (add (14-s) fun a => mulDown (14-s) a * jet B (s+p) D a m * (2048*B+8)^(γ+(14-s-a))) *
    strip s p y B m * (2048*B+1)^(8-p-D-γ)
def quoteAt (s p D y γ : Nat) (m : Fin 16) :=
  (build base s p D y γ m / base^(22-(s+p)) % base) * (2048^(3*22) * mulDown D D)
def validate (s p D y γ w : Nat) :=
  (∀ m : Fin 16,build 1 s p D y γ m < base) ∧
  ((List.finRange 16).map (quoteAt s p D y γ)).sum * 2^320 ≤ w *
    (2^500*(2^42)^44*den*2048^88)


def price (s p D y γ : Nat) :=
  let den := 2^500*(2^42)^44*den*2048^88
  (((List.finRange 16).map (quoteAt s p D y γ)).sum * 2^320 + den - 1) / den

elab "mixedPrice22 " s:num p:num D:num y:num γ:num : term => do
  return Lean.mkNatLit (price s.getNat p.getNat D.getNat y.getNat γ.getNat)

def sample := mixedPrice22 3 1 2 1 1
theorem sample_ok : validate 3 1 2 1 1 sample := by unfold validate;decide +kernel
#print axioms sample_ok
#eval sample
end RadiusMini.Mixed
