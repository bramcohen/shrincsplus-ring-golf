import Uniform2754ChainWarmProofTraceQuote

namespace WarmCore.Token
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def pair (w q j : Nat) :=
  amount w (2*j) + (if j=q then 0 else amount w (2*j+1))

def hi (v : Row) (q j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (hi v q j n) (pair (v n) q j)

def block (v : Row) (q n r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => block v q n r j + hi v q j (n+1) * r^j

def lane (v : Row) (q n r : Nat) := block v q n r (q+1)

def large := 2^1024

def pairOK (v : Row) (q n w m : Nat) :=
  lane v q n large == w && lane v q n 1 == m

def proposal (u b q n r : Nat) :=
  let xs := (List.range (n+1)).map (fun i => Proposal.estimate u b q n i)
  lane (Proposal.fromList xs) q n r

elab "warmTap " u:num b:num q:num n:num r:num : term => do
  return Lean.mkNatLit (proposal u.getNat b.getNat q.getNat n.getNat (2^r.getNat))

