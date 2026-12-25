import SignVisitPrefix
import Uniform2752AskedReads

/-! A signing prefix that records the queries asked so far. `TPrefix` is `Prefix` with an extra
index, the list of queries on the path in order. `Mirror` says a hash-oracle program makes the
same moves as a machine segment; it carries the same trace. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

inductive TPrefix (im : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → List Query → Nat → Nat → Prop where
  | next {s} (ok : post s) : TPrefix im h post s [] 0 0
  | steps {s t k c tr b o} (run : Steps im s k c t) (tail : TPrefix im h post t tr b o) :
      TPrefix im h post s tr b (c + o)
  | hash {s q tr b o} (op : QueryAt im q s)
      (tail : TPrefix im h post (writeHash s (h q)) tr b o) :
      TPrefix im h post s (q :: tr) (q.blocks + b) o
  | weaken {s tr b o B O} (run : TPrefix im h post s tr b o) (blocks : b ≤ B) (cost : o ≤ O) :
      TPrefix im h post s tr B O

variable {im : Image} {h : Hash} {post : MachineState → Prop} {s : MachineState}
  {tr : List Query} {b o : Nat}

/-- Forgetting the trace. -/
theorem TPrefix.toPrefix (run : TPrefix im h post s tr b o) : Prefix im h post s b o := by
  induction run with
  | next ok => exact .next ok
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

/-- Lifting: every prefix has some trace, with the same budgets. -/
theorem Prefix.exists_trace (run : Prefix im h post s b o) :
    ∃ tr, TPrefix im h post s tr b o := by
  induction run with
  | next ok => exact ⟨[], .next ok⟩
  | steps run _ ih => obtain ⟨tr, t⟩ := ih; exact ⟨tr, .steps run t⟩
  | hash op _ ih => obtain ⟨tr, t⟩ := ih; exact ⟨_ :: tr, .hash op t⟩
  | weaken _ hb ho ih => obtain ⟨tr, t⟩ := ih; exact ⟨tr, .weaken t hb ho⟩

/-- Prop-indexed inductives cannot return data, so the trace is a relation. It is a function of
the start state once the machine is deterministic: this is the only hypothesis needed. -/
def TraceDet (im : Image) (h : Hash) : Prop :=
  ∀ (post₁ post₂ : MachineState → Prop) (s : MachineState) (tr₁ tr₂ : List Query)
    (b₁ o₁ b₂ o₂ : Nat),
    TPrefix im h post₁ s tr₁ b₁ o₁ → TPrefix im h post₂ s tr₂ b₂ o₂ → tr₁ = tr₂

/-- The oracle program `p` makes, in order, the moves of the machine segment from `s`
to a `post` state: ordinary steps are silent, and a hash ECALL is the next query of `p`.
`tr` is the list of queries. -/
inductive Mirror {α : Type} (im : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → OracleComp HashSpec α → List Query → Prop where
  | done {s a} (ok : post s) : Mirror im h post s (pure a) []
  | steps {s t k c p tr} (run : Steps im s k c t) (tail : Mirror im h post t p tr) :
      Mirror im h post s p tr
  | ask {s q} {p} {next : BitVec 256 → OracleComp HashSpec α} {tr}
      (hp : p = (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= next)
      (op : QueryAt im q s) (tail : Mirror im h post (writeHash s (h q)) (next (h q)) tr) :
      Mirror im h post s p (q :: tr)

/-- Mirrors compute `Asked.calls`. -/
theorem Mirror.calls_eq {α : Type} {p : OracleComp HashSpec α} (m : Mirror im h post s p tr) :
    Uniform2752.Asked.calls h p = tr := by
  induction m with
  | done _ => rfl
  | steps _ _ ih => exact ih
  | @ask s q p next tr hp _ _ ih =>
    subst hp
    have e : evalWithAnswerFn h (HashSpec.query q : OracleComp HashSpec (BitVec 256)) = h q := rfl
    rw [Uniform2752.Asked.calls_bind, e]
    exact congrArg (q :: ·) ih

/-- The bridge. `Mirror` is the simulation hypothesis (the program `p` makes the queries of the
machine segment `s -> post'` in order); `tie` is the same segment as a `TPrefix`; `det` says the
machine fixes the trace. Then a machine trace from `s` is exactly `Asked.calls h p`. -/
theorem trace_eq_calls {α : Type} {p : OracleComp HashSpec α} {post' : MachineState → Prop}
    {tr' : List Query} {b' o' : Nat} (det : TraceDet im h)
    (m : Mirror im h post' s p tr') (tie : TPrefix im h post' s tr' b' o')
    (run : TPrefix im h post s tr b o) :
    tr = Uniform2752.Asked.calls h p := by
  rw [m.calls_eq]
  exact det post post' s tr tr' b o b' o' run tie

#print axioms TPrefix.toPrefix
#print axioms Prefix.exists_trace
#print axioms Mirror.calls_eq
#print axioms trace_eq_calls
end Alias29.U2752.SignLoop.Counter
