import SignLogHeadTrace2752
import SignLogTargetMatch2752

/-! Per-query permission through termination. See SignLogA5Permit2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_pure)
open Issue (Prefix TracePrefix Endpoint)
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section

open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2752.MaskClasses (row2752)

/-- Retain the non-key header check on rowless owner packets. -/
def ownerChecked (a : Uniform2752.Reuse.Mask.Addr) (q : Query) : Prop :=
  permitted a q ∧ (row2752 q = none →
    (unpackWord q.2 0).toNat % 4096 ≠ 512 ∧ (unpackWord q.2 0).toNat % 4096 ≠ 2560)

theorem checkedRing {a : Uniform2752.Reuse.Mask.Addr} {q : Query}
    (ok : permitted a q) (tag : (unpackWord q.2 0).toNat % 256 = 231) : ownerChecked a q :=
  ⟨ok,fun _ => by constructor <;> omega⟩

#print axioms checkedRing

def good (h : Hash) (C : MachineState → Prop) (a : Uniform2752.Reuse.Mask.Addr)
    (s t : MachineState) (e : ℕ) : Prop :=
  Prefix image h C s t e ∧
  ∃ zs, TracePrefix h C s t e zs ∧ ∀ q ∈ zs, ownerChecked a q

def finished (h : Hash) (C : MachineState → Prop) (a : Uniform2752.Reuse.Mask.Addr)
    (s : MachineState) : Prop :=
  ∃ t e, good h C a s t e ∧ Endpoint image C t ∧ e ≤ CYCLE_LIMIT

theorem goodTrans : ∀ h C a s t u i j,
    good h C a s t i → good h C a t u j → good h C a s u (i+j) := by
  rintro h C a s t u i j ⟨p,x,r,hx⟩ ⟨p',y,r',hy⟩
  refine ⟨p.trans p',x ++ y,r.trans r',?_⟩
  intro q mem
  exact (List.mem_append.mp mem).elim (hx q) (hy q)

/- NonceMixedChain2752 and NonceMixedPublicTrace2752. -/
namespace Chain
open Uniform2752.Digest (Place)
open Issue (ownerStop)
variable {s t u : MachineState} {p : Place} {q : Hash} {n m : ℕ}

def Listed (p : Place) (q : Hash) (s t : MachineState) (n : ℕ) (xs : List Query) :=
  Prefix image q ownerStop s t n ∧ TracePrefix q ownerStop s t n xs ∧
    ∀ a ∈ xs, ownerChecked (.leaf p) a

theorem Listed.trans {xs ys : List Query} (l : Listed p q s u n xs)
    (r : Listed p q u t m ys) : Listed p q s t (n+m) (xs ++ ys) :=
  ⟨l.1.trans r.1,l.2.1.trans r.2.1,fun a h => (List.mem_append.mp h).elim (l.2.2 a) (r.2.2 a)⟩

theorem Listed.goodPath {xs : List Query} (l : Listed p q s t n xs) :
    good q ownerStop (.leaf p) s t n := ⟨l.1,xs,l.2⟩

theorem Listed.empty (run : Prefix image q ownerStop s t n)
    (tr : TracePrefix q ownerStop s t n []) : Listed p q s t n [] :=
  ⟨run,tr,by simp⟩

theorem Listed.hash (go : ¬ ownerStop s) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (ok : ownerChecked (.leaf p) (hashInput s)) :
    Listed p q s (writeHash s (q (hashInput s))) 1 [hashInput s] :=
  ⟨Prefix.hash go op mode valid,TracePrefix.hash go op mode valid,by simpa using ok⟩

#print axioms Listed.trans
#print axioms Listed.goodPath
#print axioms Listed.empty
#print axioms Listed.hash
end Chain

variable {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr} {s t : MachineState}

theorem goodRefl : good h C a s s 0 :=
  ⟨Prefix.refl,[],TracePrefix.refl,by simp⟩

theorem goodOrdinary {i : Instruction} (go : ¬ C s)
    (op : fetch image s = some i) (step : ordinaryStep s i = some t) :
    good h C a s t 1 :=
  ⟨Prefix.ordinary go op step,[],TracePrefix.ordinary go op step,by simp⟩

theorem goodHash (go : ¬ C s) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (ok : ownerChecked a (hashInput s)) :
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
  exact fun q mem => (ok q mem).1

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
