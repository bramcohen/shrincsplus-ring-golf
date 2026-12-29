import SignHT3SavedScan

/-! Execute every remaining digest when each is skipped. The last
test branches directly to the failure instructions. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s : MachineState} {h : Hash} {n k : Nat}
  {mark : Mark} {st : St} {inv : Invariant}

private theorem one_skip (live : Live entry h mark inv (n+1) (k+1) st s)
    (record : Records inv)
    (miss : Digest.select mark st.1 (h (SaltWire.index entry h (2^25 - (n+1)))) = none) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∃ d i b, (if n = 0 then d.pc = 0x136c else
        Live entry h mark inv n (k+1) (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) d) ∧
      i ≤ 249 ∧ b ≤ 378 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel d)).charge b 1 := by
  obtain ⟨d,i,b,out,hi,hb,run⟩ := HT3.Opening.priced (live.tscan record)
  unfold Scanned at out
  dsimp only at out
  rw [miss] at out
  have one : (SaltWire.index entry h (2^25 - (n+1))).blocks = 1 := by
    unfold SaltWire.index
    rfl
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one] at hb run
  exact ⟨d,i,b,out,hi,hb,run⟩

/-- The history and paid slot count are unchanged by a skip. The
failure tail uses three instructions and no further HASH blocks. -/
theorem Live.exhausted (live : Live entry h mark inv (n+1) (k+1) st s)
    (record : Records inv)
    (skip : ∀ d, d < n+1 → Digest.select mark st.1
      (h (SaltWire.index entry h (2^25 - (d+1)))) = none) :
    ∃ last j c, last.pc = 0x136c ∧ j ≤ 249*(n+1)+3 ∧ c ≤ 378*(n+1)+3 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+j) s) =
        ⟨.failure,halt last,c,n+1⟩ := by
  induction n generalizing st s with
  | zero =>
    obtain ⟨d,i,b,pc,hi,hb,run⟩ := one_skip live record (skip 0 (by decide))
    have endpc : d.pc = 0x136c := pc
    refine ⟨d,3+i,b+3,endpc,by omega,by omega,fun fuel => ?_⟩
    rw [← Nat.add_assoc, run, failure endpc]
    rfl
  | succ n ih =>
    obtain ⟨d,i,b,next,hi,hb,run⟩ := one_skip live record (skip (n+1) (Nat.lt_succ_self _))
    rw [if_neg (by omega)] at next
    obtain ⟨last,j,c,pc,hj,hc,path⟩ := ih next (fun l lt => skip l (by omega))
    refine ⟨last,j+i,b+c,pc,by omega,by omega,fun fuel => ?_⟩
    rw [← Nat.add_assoc, run, path]
    simp only [Execution.charge, Nat.add_comm 1]

/-- Index the initial digest sequence in execution order. -/
def selection (entry : MachineState) (h : Hash) (mark : Mark) (i : ℕ) : Option Place :=
  Digest.select mark [] (h (SaltWire.index entry h i))

structure FirstSalt (entry : MachineState) (h : Hash) (mark : Mark)
    (r : ℕ) (p : Place) : Prop where
  limit : r < 2^25
  skip : ∀ i, i < r → selection entry h mark i = none
  hit : selection entry h mark r = some p

theorem first_or_none (entry : MachineState) (h : Hash) (mark : Mark) :
    (∃ r p, FirstSalt entry h mark r p) ∨
      ∀ i, i < 2^25 → selection entry h mark i = none := by
  classical
  by_cases has : ∃ r, r < 2^25 ∧ ∃ p, selection entry h mark r = some p
  · obtain ⟨bound,p,hit⟩ := Nat.find_spec has
    refine .inl ⟨Nat.find has,p,bound,?_,hit⟩
    intro i hi
    cases out : selection entry h mark i with
    | none => rfl
    | some q => exact (Nat.find_min has hi ⟨lt_trans hi bound,q,out⟩).elim
  · refine .inr (fun i hi => ?_)
    cases out : selection entry h mark i with
    | none => rfl
    | some q => exact (has ⟨i,hi,q,out⟩).elim

#print axioms Live.exhausted
#print axioms first_or_none
end Alias29.U2752.Signer.Scan
