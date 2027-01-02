import SignLogHeadTrace2752
import SignLogTargetMatch2752

/-! Per-query permission through termination. See SignLogA5Permit2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_pure)
open Issue (Prefix TracePrefix Endpoint)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section

def good (h : Hash) (C : MachineState → Prop) (a : Uniform2752.Reuse.Mask.Addr)
    (s t : MachineState) (e : ℕ) : Prop :=
  Prefix image h C s t e ∧
  ∃ zs, TracePrefix h C s t e zs ∧ ∀ q ∈ zs, permitted a q

/-- A permitted prefix with the exact compression charge of its own tape. -/
def GoodBlocks (h : Hash) (C : MachineState → Prop) (a : Uniform2752.Reuse.Mask.Addr)
    (s t : MachineState) (e b : ℕ) : Prop :=
  Prefix image h C s t e ∧ ∃ qs, TracePrefix h C s t e qs ∧
    (∀ q ∈ qs, permitted a q) ∧ (qs.map Query.blocks).sum = b

theorem GoodBlocks.good {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr}
    {s t : MachineState} {e b : ℕ} (run : GoodBlocks h C a s t e b) :
    good h C a s t e := by
  obtain ⟨path,qs,trace,allowed,_⟩ := run
  exact ⟨path,qs,trace,allowed⟩

theorem GoodBlocks.dry {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr}
    {s t : MachineState} {e : ℕ} (path : Prefix image h C s t e)
    (trace : TracePrefix h C s t e []) : GoodBlocks h C a s t e 0 :=
  ⟨path,[],trace,by simp,rfl⟩

theorem GoodBlocks.singleton {h : Hash} {C : MachineState → Prop}
    {a : Uniform2752.Reuse.Mask.Addr} {s t : MachineState} {e : ℕ} {q : Query}
    (path : Prefix image h C s t e) (trace : TracePrefix h C s t e [q])
    (allowed : permitted a q) : GoodBlocks h C a s t e q.blocks := by
  refine ⟨path,[q],trace,?_,by simp⟩
  intro packet mem
  rw [List.mem_singleton] at mem
  exact mem.symm ▸ allowed

theorem GoodBlocks.trans {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr}
    {s t u : MachineState} {i j b c : ℕ} (first : GoodBlocks h C a s t i b)
    (next : GoodBlocks h C a t u j c) : GoodBlocks h C a s u (i+j) (b+c) := by
  obtain ⟨path,qs,tape,allowed,price⟩ := first
  obtain ⟨rest,rs,tail,permit,cost⟩ := next
  refine ⟨path.trans rest,qs ++ rs,tape.trans tail,?_,?_⟩
  · intro q mem
    exact (List.mem_append.mp mem).elim (allowed q) (permit q)
  · rw [List.map_append,List.sum_append,price,cost]

def finished (h : Hash) (C : MachineState → Prop) (a : Uniform2752.Reuse.Mask.Addr)
    (s : MachineState) : Prop :=
  ∃ t e, good h C a s t e ∧ Endpoint image C t ∧ e ≤ CYCLE_LIMIT

theorem goodTrans : ∀ h C a s t u i j,
    good h C a s t i → good h C a t u j → good h C a s u (i+j) := by
  rintro h C a s t u i j ⟨p,x,r,hx⟩ ⟨p',y,r',hy⟩
  refine ⟨p.trans p',x ++ y,r.trans r',?_⟩
  intro q mem
  exact (List.mem_append.mp mem).elim (hx q) (hy q)

variable {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr} {s t : MachineState}

theorem goodRefl : good h C a s s 0 :=
  ⟨Prefix.refl,[],TracePrefix.refl,by simp⟩

theorem goodOrdinary {i : Instruction} (go : ¬ C s)
    (op : fetch image s = some i) (step : ordinaryStep s i = some t) :
    good h C a s t 1 :=
  ⟨Prefix.ordinary go op step,[],TracePrefix.ordinary go op step,by simp⟩

theorem goodHash (go : ¬ C s) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (ok : permitted a (hashInput s)) :
    good h C a s (writeHash s (h (hashInput s))) 1 :=
  ⟨Prefix.hash go op mode valid,[hashInput s],TracePrefix.hash go op mode valid,
    by simpa using ok⟩

theorem endpointCalls (done : Endpoint image C t) (k : ℕ) :
    calls h (selfRunUntil image C k t) = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [selfRunUntil]
    split
    · rw [calls_pure]
    next no =>
      obtain ⟨op,mode⟩ := Or.resolve_left done no
      rw [op]
      simp only [mode,show decide ((1 : Word) = 0) = false by decide,
        Bool.false_and,Bool.false_eq_true,if_false,calls_pure]

theorem goodFinish : ∀ h C a s, finished h C a s →
    Clean h a (selfRunUntil image C CYCLE_LIMIT s) := by
  rintro h C a s ⟨t,e,⟨_,zs,tr,ok⟩,done,room⟩
  unfold Clean
  have eq := tr (CYCLE_LIMIT-e)
  rw [Nat.sub_add_cancel room,endpointCalls done,List.append_nil] at eq
  rw [eq]
  exact ok

theorem goodLoop {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr}
    (P : ℕ → MachineState → ℕ → Prop)
    (step : ∀ n s b, P n s b →
      Endpoint image C s ∨
      ∃ t e m, good h C a s t e ∧ m < n ∧ e ≤ b ∧ P m t (b-e))
    {n s b} (start : P n s b) (room : b ≤ CYCLE_LIMIT) :
    finished h C a s := by
  have loop : ∀ r u f, P r u f →
      ∃ z j, good h C a u z j ∧ Endpoint image C z ∧ j ≤ f := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro u f live
      rcases step r u f live with done | ⟨t,e,m,seg,lt,le,nextP⟩
      · exact ⟨u,0,goodRefl,done,Nat.zero_le _⟩
      obtain ⟨z,j,rest,last,bound⟩ := ih m lt t (f-e) nextP
      exact ⟨z,e+j,goodTrans h C a u t z e j seg rest,last,by omega⟩
  obtain ⟨z,j,path,last,bound⟩ := loop n s b start
  exact ⟨z,j,path,last,bound.trans room⟩

#print axioms goodTrans
#print axioms goodRefl
#print axioms goodOrdinary
#print axioms goodHash
#print axioms endpointCalls
#print axioms goodFinish
#print axioms goodLoop
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
