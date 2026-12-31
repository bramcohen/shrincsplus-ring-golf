# Retain the exact chain requests

Transcribe the chain trace of NonceExitCalls2752 at a198c0b72.
Use the same binder order as SignLogA5MenuChain2752. In namespace
Chain write

~~~lean
def Listed (p : Place) (q : Hash) (s t : MachineState) (n : ℕ) (xs : List Query) :=
  Prefix image q ownerStop s t n ∧ TracePrefix q ownerStop s t n xs ∧
    ∀ a ∈ xs, permitted (.leaf p) a

def remaining (q : Hash) (hdr : Word) (base : ℕ) : ℕ → Triple → List Query
  | 0, _ => []
  | n+1, x => query hdr (serial base n) x zero ::
      remaining q hdr base n (absorb q hdr (serial base n) x zero)

def requests (q : Hash) (s : MachineState) (hdr : Word) (base nonce : ℕ) :=
  query hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7)) ::
    remaining q hdr base 7 (initial q s hdr base nonce)
~~~

Replace the good clause of run by Listed with requests to obtain
runListed. Its projection to good gives the original API.
Concatenate using Prefix.trans and TracePrefix.trans and split
membership. In quiet use the empty list. In replay concatenate
the two empty quiet segments around TracePrefix.hash at the
same state identified by sameCall. Prepared.input rewrites the
singleton. Thus first has exactly the head above and unaryStep
the head of remaining. At degree zero check and finish both
have empty lists. At n+1 concatenate check, unaryStep and the
induction at the absorbed triple. The optional save is inside
the empty check segment. This proves the remaining list at
every capture degree. Concatenate first and tail for runListed.
