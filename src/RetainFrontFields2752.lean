import RetainRearProgram2752

namespace RetainFrontFields2752
set_option autoImplicit false

def ends (far : Bool) (j : Nat) (flag : Bool) : Nat :=
  if flag then 2^(j+1-far.toNat) else (if far ∧ j = 1 then 1 else 2)*1024

def middle (far : Bool) (j : Nat) (flag : Bool) : Nat :=
  if flag then 2^(j+1) else (2^(j-far.toNat)-1)*1024

def fee (far : Bool) (j : Nat) (flag : Bool) : Nat :=
  ends far j flag +
    if 0 < (2^(j-far.toNat)-1 : Nat) then middle far j flag else 0

def plain (q i v : Nat) (g : Bool → Nat) : WarmDemand2752.Level :=
  ⟨v, g false, g true, 0, 0, WarmPolicy2752.policy q i v⟩

def first (q d : Nat) (far : Bool) (j : Nat) :=
  plain q d (RetainRearFields2752.credit 8 j) (fee far j)

def early (q i j : Nat) :=
  plain q (4+i) (RetainRearFields2752.credit 8 j) (RetainRearFields2752.basic 0 j)

def anchor : WarmDemand2752.Level := ⟨0,1024,2,0,0,0⟩

def mode (q : Nat) (big : Bool) : WarmRaw2752.Mode :=
  ⟨if big then max 104 (32+6*(q-1)) else 170, false⟩

def root (q z i μ : Nat) :=
  WarmCaps2752.invoice z q (29+i) q - μ*2^(i+1)

def start (q z d k μ : Nat) (far : Bool) :=
  WarmCaps2752.start z q d k far - μ*2^(d+1)

end RetainFrontFields2752
