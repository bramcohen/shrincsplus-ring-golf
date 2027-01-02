import Alias29Sim
import Uniform2752AskedReads
import SignLogHT3LivePrice2752
import SignLogSlice2752
import SignLogHeadTrace2752
import SignLogUntilPrefix2752
import SignLogHT3SliceCode2752
import HT3Matched2752
import TopCall2752

namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Asked (calls calls_bind calls_pure)
inductive Route (im : Image) (h : Hash) :
    MachineState → MachineState → Nat → List Query → Prop where
  | refl {s} : Route im h s s 0 []
  | step {s t u i n qs} (op : fetch im s = some i) (run : ordinaryStep s i = some t)
      (tail : Route im h t u n qs) : Route im h s u (n+1) qs
  | hash {s u n qs} (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true)
      (tail : Route im h (writeHash s (h (hashInput s))) u n qs) :
      Route im h s u (n+1) (hashInput s :: qs)

variable {im : Image} {h : Hash} {s : MachineState} {M : Nat} {α : Type}
  {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

private theorem same_calls {R : Execution → α → Nat → Nat → Prop}
    {x : OracleComp HashSpec Execution} (sim : ExecSim R x A) :
    calls h x = calls h A := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih]

private theorem close_sim (sim : SimRun im s A M P)
    (stop : ∀ t a c, P t a c → c.steps ≤ M → fetch im t = none) :
    ExecSim (fun e a _ _ => ∃ c, P e.state a c ∧ c.steps ≤ M) (execute im M s) A := by
  have close := sim M le_rfl (fun a => pure a)
    (fun e a _ _ => ∃ c, P e.state a c ∧ c.steps ≤ M)
  rw [bind_pure] at close
  apply close
  rintro t a c ⟨ok,_⟩ le
  cases M - c.steps with
  | zero => rw [execute]; exact .pure ⟨c,ok,le⟩
  | succ k => rw [execute,stop t a c ok le]; exact .pure ⟨c,ok,le⟩

private theorem execute_route (im : Image) (h : Hash) (M : Nat) (s : MachineState) :
    ∃ n ≤ M, Route im h s (evalWithAnswerFn h (execute im M s)).state n
      (calls h (execute im M s)) := by
  induction M generalizing s with
  | zero => rw [execute]; exact ⟨0,le_rfl,.refl⟩
  | succ M ih =>
    rw [execute]
    split
    · exact ⟨0,Nat.zero_le _,.refl⟩
    next op =>
      split
      next good =>
        obtain ⟨n,le,path⟩ := ih (writeHash s (h (hashInput s)))
        have eq : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true := by simpa using good
        simp only [evalWithAnswerFn_bind,
          evalWithAnswerFn_pure,calls_bind,calls_pure,List.append_nil]
        exact ⟨n+1,Nat.succ_le_succ le,.hash op eq.1 eq.2 path⟩
      · split <;> exact ⟨0,Nat.zero_le _,.refl⟩
    next i _ op =>
      split
      · exact ⟨0,Nat.zero_le _,.refl⟩
      next t run =>
        obtain ⟨n,le,path⟩ := ih t
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,
          List.append_nil]
        exact ⟨n+1,Nat.succ_le_succ le,.step op run path⟩

theorem route_of_sim (h : Hash) (sim : SimRun im s A M P)
    (stop : ∀ t a c, P t a c → c.steps ≤ M → fetch im t = none) :
    ∃ t c n, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ n ≤ M ∧
      Route im h s t n (calls h A) := by
  have closed := close_sim sim stop
  obtain ⟨c,ok,le⟩ := closed.eval h
  obtain ⟨n,bound,path⟩ := execute_route im h M s
  rw [same_calls closed] at path
  exact ⟨_,c,n,ok,le,bound,path⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog.Scan.PathWindow (slice slice_fetch)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls)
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
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752.Asked (calls)
def topWindow := window image 0x5808

def topCut (s : MachineState) := s.pc = 0x11cc ∨ s.pc = 0x1238

theorem top_blocks (c : HT3.Matched.Blocks image 0x5808) :
    HT3.Matched.Blocks topWindow 0x5808 := by
  refine ⟨window_code ?_ c.hash,window_code ?_ c.twins,window_code ?_ c.scan,
    window_code ?_ c.batch.batch,?_⟩
  · decide
  · decide
  · decide
  · decide
  · unfold TopCombine.Code
    exact window_code (by decide) c.batch.combine

theorem top_call (c : TopCall.Code image 0x5808) : TopCall.Code topWindow 0x5808 :=
  ⟨window_code (by decide) c.enter,window_code (by decide) c.exit⟩

private theorem top_clear (u : MachineState) (lo : (0x5808 : Word).toNat ≤ u.pc.toNat) :
    u.pc ≠ 0x1010 ∧ ¬ topCut u := by
  constructor
  · intro e; rw [e] at lo; exact absurd lo (by decide)
  · rintro (e|e) <;> rw [e] at lo <;> exact absurd lo (by decide)

variable {s u : MachineState} {M d : Nat} {α : Type} {h : Hash}
  {A : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

theorem top_path (h : Hash) (size : image.code.length = 8006)
    (sim : SimRun topWindow s A M P)
    (ret : ∀ t a c, P t a c → c.steps ≤ M → t.pc = 0x1010) :
    ∃ t c n, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ n ≤ M ∧
      Path h topCut s t n (calls h A) := by
  have code : CodeAt image 0x5808 (suffix image 0x5808) :=
    suffix_at (by decide) (by decide) (by rw [size]; decide)
  exact path_of_sim h code top_clear sim ret

theorem top_priced {post : MachineState → Prop} {qs : List Query}
    (start : Path h topCut u s d qs) (size : image.code.length = 8006)
    (sim : SimRun topWindow s A M P)
    (ret : ∀ t a c, P t a c → c.steps ≤ M → t.pc = 0x1010)
    (price : FixedSegment image h post u 609051 4408522852)
    (ends : ∀ v, post v → v.pc = 0x1010) :
    ∃ t c k, P t (evalWithAnswerFn h A) c ∧ c.steps ≤ M ∧ k ≤ 4416094483 ∧
      Path h topCut u t k (qs ++ calls h A) := by
  obtain ⟨t,c,n,ok,le,_,path⟩ := top_path h size sim ret
  have all := start.trans path
  exact ⟨t,c,d+n,ok,le,all.priced price ends,all⟩
end
#print axioms top_blocks
#print axioms top_call
#print axioms top_path
#print axioms top_priced
end Alias29.U2752.SignerLog.HT3Return
