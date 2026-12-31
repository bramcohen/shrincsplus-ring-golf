# An ordered prefix from the reached state

At c6c23853e move the following statements and their existing
proofs into HT3LaunchOrderedPrefix2752 importing HT3LaunchCallTrace.
Keep the namespace Alias29.U2752.HT3.Launch.Group and its opens.

```lean
variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {p c b i k : Nat}

/-- Any unfinished execution has the same call prefix with more fuel. -/
private theorem calls_split (im : Image) (h : Hash) : ∀ n s,
    let r := evalWithAnswerFn h (Riscv.execute im n s)
    r.exit = .unfinished → ∀ fuel,
      calls h (Riscv.execute im (fuel+n) s) =
        calls h (Riscv.execute im n s) ++ calls h (Riscv.execute im fuel r.state)

theorem CallTrace.of_run (run : Runs m h s z p c b) :
    CallTrace m h s z p (calls h (Riscv.execute m.image p s))
```

Induct on n with arbitrary initial state. At zero the first call
list is empty and the returned state is the input. For n+1 unfold
both executions once after rewriting fuel+(n+1) as (fuel+n)+1.
An immediate exit contradicts unfinished, including both statuses
of the terminating system call. An ordinary step binds a pure
successor, adds no call and leaves the unfinished hypothesis for
the induction at that successor. A hash step binds the same answer
in both executions because h and the current state agree. The tail
therefore starts at writeHash s (h (hashInput s)) in both runs.
Apply induction there and prepend hashInput s. This retains every
occurrence in order even when inputs repeat.

Specialize run at zero remaining fuel. Project exit and state to
obtain unfinished and the returned state z. For arbitrary remaining
fuel apply calls_split and substitute z. This proves the path field
without identifying the number of calls with b.

Import the new module from HT3LaunchImageCalls to preserve readout.
Redirect SignLogA5TraceBound2752 and Uniform2752KeygenPrefix and
retain HT3FirstEntry2752 and HT3Descent2752 on the keygen path.
The extra consumer SignLogHT3LeafPart2752 on 5ea7ad0ca needs the
same redirection when combined. This realizes the ordered call
part of SignerResourceTrade2752 within its existing reserve.
