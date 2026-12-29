import WarmPolicy2752
import WarmCaps2752

namespace RetainRearFields2752
set_option autoImplicit false

def depth (d : Nat) := if d ≤ 1 then 8 else 7

def credit (J j : Nat) := 2^(9-j) - 2^(9-J)

def edgeFee (d j : Nat) (flag : Bool) :=
  if flag then 2^(10+j-min 9 (11-d)) else (if j = 0 then 1 else 2)*1024

def innerFee (d j : Nat) (flag : Bool) :=
  if flag then 2^(10+(j+1)-min 10 (11-d)) else (2^j-1)*1024

def units (w d j : Nat) :=
  let g := if w = 1 then 10 else if w = 2 then 9 else 8
  if 4+d+j < g then 0 else 2^(11-max (1+d+j) g)

def basic (d j : Nat) (flag : Bool) :=
  edgeFee d j flag + if j = 0 then 0 else innerFee d j flag

def weighted (w d j : Nat) (flag : Bool) :=
  units w d j * edgeFee d j flag +
    if j = 0 then 0 else units w d (j+1) * innerFee d j flag

def entry (q w d J j : Nat) : WarmDemand2752.Level :=
  ⟨credit J j, basic d j false, basic d j true, weighted w d j false,
    weighted w d j true, WarmPolicy2752.policy q (8+d) (credit J j)⟩

def levels (q w d J : Nat) := (List.range J).map (entry q w d J)

def root (q z d n : Nat) := WarmCaps2752.invoice z q (8+d+25) n

end RetainRearFields2752
