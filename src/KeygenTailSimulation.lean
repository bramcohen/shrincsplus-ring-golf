import Keygen2752
import SimRunReject

/-! Section 3.2. A simulation of the keygen tail in the form used by
Alias29PkTail can supply a FinalPath. Equality of the total block and
call counts forces every query to occupy one block, on every branch.
Only the actual HALT instruction costs a cycle outside the path. -/

namespace Alias29.U2752.Keygen
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
set_option autoImplicit false

variable {s : Submission} {t u : MachineState} {p : OracleComp HashSpec PublicKey}
    {n aux : Nat} {R : Execution → PublicKey → Nat → Nat → Prop}

private theorem prepend {i : Instruction} (hf : fetch (s.image .keygen) t = some i)
    (step : ordinaryStep t i = some u) (tail : FinalPath s u p n aux) :
    FinalPath s t p n (instructionCycles i + aux) := by
  cases tail with
  | finish st le out => exact .finish (.step hf step st) (Nat.add_le_add_left le _) out
  | hash st le op mode args input one next =>
    refine .hash (.step hf step st) (Nat.add_le_add_left le _) op mode args input one ?_
    simpa only [Nat.add_sub_add_left] using next

private theorem complete {exec : OracleComp HashSpec Execution} (run : ExecSim R exec p) :
    ∃ e v b c, R e v b c ∧ c ≤ b := by
  induction run with
  | pure h => exact ⟨_,_,_,_,h,le_rfl⟩
  | @query_bind _ q _ _ _ ih =>
    obtain ⟨e,v,b,c,h,le⟩ := ih 0
    exact ⟨e,v,_,_,h,Nat.add_le_add (Nat.succ_pos _) le⟩

-- Observe the next call on the execution side. Like the ideal-side
-- inversion in Alias29TreeLeafSim, this avoids dependent elimination on bind.
private def headCall : OracleComp HashSpec Execution →
    Option (Query × (BitVec 256 → OracleComp HashSpec Execution))
  | .pure _ => none
  | .liftBind q f => some (q, f)

private theorem query_cases {q : Query} {k : BitVec 256 → OracleComp HashSpec Execution}
    (run : ExecSim R (hQuery q >>= k) p) :
    ∃ g, p = (hQuery q >>= g) ∧ ∀ a, ExecSim
      (fun e v b c => R e v (q.blocks+b) (1+c)) (k a) (g a) := by
  generalize he : (hQuery q >>= k) = m at run
  cases run with
  | pure _ =>
    have eq : some (q, k) = none := congrArg headCall he
    contradiction
  | @query_bind _ q' f g h =>
    have eq : some (q, k) = some (q', f) := congrArg headCall he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨g, rfl, h⟩

/-- Strip an accumulated machine charge without altering the ideal continuation. -/
private theorem unmap {exec : OracleComp HashSpec Execution} (f : Execution → Execution)
    (run : ExecSim R (f <$> exec) p) :
    ExecSim (fun e v b c => R (f e) v b c) exec p := by
  induction exec using OracleComp.inductionOn generalizing R p with
  | pure e =>
    rw [map_pure] at run
    cases run with
    | pure h => exact .pure h
  | query_bind q k ih =>
    rw [map_bind] at run
    obtain ⟨g, rfl, branch⟩ := query_cases run
    exact .query_bind fun a => ih a (branch a)

private theorem pure_cases {e : Execution} (run : ExecSim R (pure e) p) :
    ∃ v, p = pure v ∧ R e v 0 0 := by
  cases run with
  | pure h => exact ⟨_,rfl,h⟩

private def Ends (s : Submission) (n budget : Nat) (e : Execution) (v : PublicKey)
    (b c : Nat) : Prop :=
  Written s e.state v ∧ e.exit = .success ∧ b = n ∧ c = n ∧ e.cycles ≤ budget

private theorem recover {budget : Nat} (fuel : Nat)
    (sim : ExecSim (Ends s n budget) (Riscv.execute (s.image .keygen) fuel t) p) :
    130*n + 1 ≤ budget ∧ FinalPath s t p n (budget - (130*n + 1)) := by
  induction fuel generalizing n budget t p with
  | zero =>
    rw [Riscv.execute] at sim
    obtain ⟨_, _, _, bad, _⟩ := pure_cases sim
    contradiction
  | succ fuel ih =>
    rcases hf : fetch (s.image .keygen) t with _ | i
    · rw [Riscv.execute, hf] at sim
      obtain ⟨_, _, _, bad, _⟩ := pure_cases sim
      contradiction
    rcases Classical.em (i = .base .ECALL) with hi | hi
    · subst i
      by_cases halt : t.getReg .x5 = 1
      · rw [execute_halt _ hf halt] at sim
        obtain ⟨v, rfl, w, _, hb, _, le⟩ := pure_cases sim
        subst n
        change 1 ≤ budget at le
        exact ⟨le, .finish (.refl t) (Nat.zero_le _) w⟩
      by_cases ok : t.getReg .x5 = 0 ∧ hashArgumentsValid t = true
      · rw [execute_hash _ hf ok.1 ok.2] at sim
        obtain ⟨g, rfl, branch⟩ := query_cases sim
        -- Every continuation uses at least as many blocks as calls. A
        -- multi-block head would contradict equality of the two totals.
        obtain ⟨_, _, b, c, ⟨_, _, hb, hc, _⟩, le⟩ := complete (branch 0)
        have one : (hashInput t).blocks = 1 := by
          unfold Query.blocks at *
          omega
        cases n with
        | zero => omega
        | succ n =>
          have tail (a : BitVec 256) := by
            apply ih (n := n) (budget := budget - 130) (t := writeHash t a) (p := g a)
            refine (unmap _ (branch a)).conseq ?_
            rintro e v bl ca ⟨w, done, blks, calls, cost⟩
            simp only [Execution.charge, ORACLE_QUERY_RISCV_CYCLES, one] at cost blks
            exact ⟨w, done, by omega, by omega, by omega⟩
          have min := (tail 0).1
          refine ⟨by omega, .hash (.refl t) (Nat.zero_le _) hf ok.1 ok.2 rfl one ?_⟩
          intro a
          convert (tail a).2 using 1
          omega
      · simp only [Riscv.execute, hf, Bool.and_eq_true, decide_eq_true_eq] at sim
        rw [if_neg ok, if_neg halt] at sim
        obtain ⟨_, _, _, bad, _⟩ := pure_cases sim
        contradiction
    · rcases hs : ordinaryStep t i with _ | u
      · rw [execute_pure_ordinary_none _ hf hi hs] at sim
        obtain ⟨_, _, _, bad, _⟩ := pure_cases sim
        contradiction
      rw [execute_ordinary _ hf hs] at sim
      have tail : ExecSim (Ends s n (budget - instructionCycles i))
          (Riscv.execute (s.image .keygen) fuel u) p := by
        refine (unmap _ sim).conseq ?_
        rintro e v b c ⟨w, done, hb, hc, cost⟩
        simp only [Execution.charge] at cost
        exact ⟨w, done, hb, hc, by omega⟩
      obtain ⟨min, path⟩ := ih tail
      refine ⟨by omega, ?_⟩
      convert prepend hf hs path using 1
      omega

/-- Recover the explicit paths from a simulation with *any* proven step bound. -/
theorem FinalPath.of_sim {steps : Nat}
    (run : SimRun (s.image .keygen) t p steps (Final s n aux)) : FinalPath s t p n aux := by
  have sim : ExecSim (Ends s n (130*n + aux + 1))
      (Riscv.execute (s.image .keygen) (steps+1) t) p := by
    refine run.halt le_rfl ?_
    rintro u v c ⟨w, blocks, calls, le⟩ _
    exact ⟨w.1, w.2.1, w, by simp [w.2.2.1], blocks, calls, Nat.add_le_add_right le _⟩
  convert (recover _ sim).2 using 1
  omega

theorem FinalPath.iff_sim :
    FinalPath s t p n aux ↔ SimRun (s.image .keygen) t p (aux+n) (Final s n aux) :=
  ⟨FinalPath.sim, FinalPath.of_sim⟩

/-- Entry, top-tree and tail contracts in the form of Alias29PkExecution
and Alias29PkTail. The tail can use the returned machine state and the
tree result, including a miss. The bound on its steps is independent of
the ordinary cycle allowance. No particular image or layout is assumed. -/
theorem Local.of_sim {A : Type} {d : Plan A} {sk : SecretKey} {b : Budget}
    {k w steps : Nat} {ret : MachineState → Option A → Prop}
    (entry : Steps (s.image .keygen) (initialState s .keygen sk) k w t)
    (fits : w ≤ b.entry)
    (tree : SimRun (s.image .keygen) t (d.tree sk) b.treeLimit (fun u x c =>
      (c.blocks ≤ b.treeBlocks ∧ c.calls ≤ c.blocks ∧ c.cycles ≤ 130*c.blocks + b.treeAux) ∧
      ret u x))
    (tail : ∀ u x, ret u x → SimRun (s.image .keygen) u (d.root (x.getD d.fallback)) steps
      (fun z pk c => Written s z pk ∧ c.cycles ≤ 130*c.blocks + b.rootAux ∧
        c.blocks = 3 ∧ c.calls = 3)) :
    Local s b d sk := by
  refine ⟨t, k, w, entry, fits, tree.conseq le_rfl ?_⟩
  rintro u x c ⟨⟨blocks, _, cycles⟩, returned⟩ _
  refine ⟨blocks, cycles, FinalPath.of_sim ((tail u x returned).conseq le_rfl ?_)⟩
  rintro z pk cost ⟨done, le, hb, hc⟩ _
  exact ⟨done, hb, hc, by rwa [hb] at le⟩

#print axioms FinalPath.of_sim
#print axioms FinalPath.iff_sim
#print axioms Local.of_sim

end Alias29.U2752.Keygen
