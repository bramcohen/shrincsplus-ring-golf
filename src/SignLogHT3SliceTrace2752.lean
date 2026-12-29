import SignLogHT3Route2752
import SignLogHT3LivePrice2752
import SignLogSlice2752
import SignLogPathCalls2752
import SignLogUntilPrefix2752

/-! See docs/reduction/SignLogHT3SliceTrace2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.Scan.PathWindow (slice slice_fetch)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls)
set_option autoImplicit false

variable {s t : MachineState} {p : Word} {xs : List (BitVec 32)} {h : Hash}
  {n M : Nat} {qs : List Query} {cut : MachineState → Prop}
  {α : Type} {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

structure Path (h : Hash) (cut : MachineState → Prop) (s t : MachineState)
    (n : Nat) (qs : List Query) : Prop where
  live : LivePath image h s t n
  observed : Prefix image h cut s t n
  trace : TracePrefix h cut s t n qs

theorem Path.trans {u : MachineState} {k : Nat} {rs : List Query}
    (a : Path h cut s t n qs) (d : Path h cut t u k rs) :
    Path h cut s u (n+k) (qs ++ rs) :=
  ⟨a.live.trans d.live,a.observed.trans d.observed,a.trace.trans d.trace⟩

theorem Route.lift (code : CodeAt image p xs)
    (clear : ∀ u : MachineState, p.toNat ≤ u.pc.toNat → u.pc ≠ 0x1010 ∧ ¬ cut u)
    (run : Route (slice p xs) h s t n qs) : Path h cut s t n qs := by
  induction run with
  | refl => exact ⟨.refl,.refl,.refl⟩
  | @step s t u i n qs op run _ ih =>
    obtain ⟨f,lo,_⟩ := slice_fetch code op
    obtain ⟨away,go⟩ := clear s lo
    refine ⟨.step away f run ih.live,?_,?_⟩
    · rw [Nat.add_comm n 1]
      exact (Prefix.ordinary go f run).trans ih.observed
    · rw [Nat.add_comm n 1]
      exact (TracePrefix.ordinary go f run).trans ih.trace
  | @hash s u n qs op mode valid _ ih =>
    obtain ⟨f,lo,_⟩ := slice_fetch code op
    obtain ⟨away,go⟩ := clear s lo
    refine ⟨.hash away f mode valid ih.live,?_,?_⟩
    · rw [Nat.add_comm n 1]
      exact (Prefix.hash go f mode valid).trans ih.observed
    · rw [Nat.add_comm n 1]
      exact (TracePrefix.hash go f mode valid).trans ih.trace

theorem path_of_sim (h : Hash) (code : CodeAt image p xs)
    (clear : ∀ u : MachineState, p.toNat ≤ u.pc.toNat → u.pc ≠ 0x1010 ∧ ¬ cut u)
    (sim : SimRun (slice p xs) s A M P)
    (ret : ∀ t a c, P t a c → c.steps ≤ M → t.pc = 0x1010) :
    ∃ t c n, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ n ≤ M ∧
      Path h cut s t n (calls h A) := by
  have stop (t a c) (ok : P t a c) (le : c.steps ≤ M) : fetch (slice p xs) t = none := by
    cases e : fetch (slice p xs) t with
    | none => rfl
    | some i => exact absurd (ret t a c ok le) (clear t (slice_fetch code e).2.1).1
  obtain ⟨t,c,n,ok,le,bound,path⟩ := route_of_sim h sim stop
  exact ⟨t,c,n,ok,le,bound,path.lift code clear⟩

theorem Path.priced {post : MachineState → Prop}
    (path : Path h cut s t n qs)
    (price : FixedSegment image h post s 609051 4408522852)
    (ends : ∀ v, post v → v.pc = 0x1010) : n ≤ 4416094483 :=
  (path.live.priced price ends).trans (by decide)

#print axioms Path.trans
#print axioms Route.lift
#print axioms path_of_sim
#print axioms Path.priced
end Alias29.U2752.SignerLog.HT3Return
