import Uniform2754CompleteRankRaw

namespace Uniform2754.RankRaw

def base (u v : Nat) := 2^(24 + 22*(u+v))

def entry (P : Book) (u v i : Nat) :=
  calculate P u v (base u v) / (base u v)^i % base u v

def bitAt (m : Fin 16) (a : Fin 4) := (m.val >>> a.val) % 2

def addBit (m : Fin 16) (a : Fin 4) : Fin 16 :=
  ⟨(m.val ||| 2^a.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Require agreement at each indicated position, starting with cumulative counts. -/
def sieve (f : Fin 16 → Nat) : List (Fin 4) → Fin 16 → Nat
  | [], m => f m
  | a :: l, m =>
    if bitAt m a = 1 then sieve f l m else sieve f l m - sieve f l (addBit m a)

def coefficient (B : Fin 16 → Book) (u v i : Nat) :=
  sieve (fun m => entry (B m) u v i) [0,1,2,3]

end Uniform2754.RankRaw
