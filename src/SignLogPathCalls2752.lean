import SignLogPathCut2752
import SignLogIssueCarry2752

/-! See docs/reduction/SignLogPathCalls2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs lower resultPC)
open Uniform2752.Asked (calls calls_bind calls_pure)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def TracePrefix (h : Hash) (cut : MachineState → Prop)
    (s t : MachineState) (n : ℕ) (qs : List Query) : Prop :=
  ∀ k, calls h (selfRunUntil image cut (k+n) s) =
    qs ++ calls h (selfRunUntil image cut k t)

namespace TracePrefix
variable {h : Hash} {s t u : MachineState} {cut : MachineState → Prop}
    {qs rs : List Query} {n m c : ℕ}

theorem refl : TracePrefix h cut s s 0 [] := fun _ => rfl

theorem trans (a : TracePrefix h cut s t n qs) (b : TracePrefix h cut t u m rs) :
    TracePrefix h cut s u (n+m) (qs ++ rs) := by
  intro k
  rw [show k+(n+m) = k+m+n by omega,a (k+m),b k,List.append_assoc]

private theorem mapped {α β : Type} (h : Hash) (f : α → β) (x : OracleComp HashSpec α) :
    calls h (f <$> x) = calls h x := by
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,List.append_nil]

theorem ordinary {i : Instruction} (go : ¬ cut s)
    (op : fetch image s = some i) (step : ordinaryStep s i = some t) :
    TracePrefix h cut s t 1 [] := by
  intro k
  conv_lhs => rw [selfRunUntil,if_neg go,op]
  split
  · contradiction
  next eq => exact absurd (Option.some.inj eq) (ordinaryStep_ne_ecall step)
  next j _ eq =>
    have e : i = j := Option.some.inj eq
    subst j
    simp only [step,mapped,List.nil_append]

theorem hash (go : ¬ cut s) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) :
    TracePrefix h cut s (writeHash s (h (hashInput s))) 1 [hashInput s] := by
  intro k
  conv_lhs => rw [selfRunUntil,if_neg go,op]
  simp only [mode,valid,decide_true,Bool.and_self,if_true,calls_bind,
    evalWithAnswerFn_hQuery,mapped] <;> rfl

theorem empty (h : Hash) (run : Steps image s n c t) (last : cut t) (k : ℕ) :
    calls h (selfRunUntil image cut k s) = [] := by
  induction run generalizing k with
  | refl =>
    cases k with
    | zero => rfl
    | succ k => rw [selfRunUntil,if_pos last,calls_pure]
  | @step s u t i n c op step rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases go : cut s
      · rw [selfRunUntil,if_pos go,calls_pure]
      · rw [ordinary (h := h) go op step k,List.nil_append]
        apply ih <;> assumption

theorem finish (a : TracePrefix h cut s t n qs)
    (run : Steps image t m c u) (last : cut u) {k : ℕ} (room : n ≤ k) :
    queryTrace h (selfRunUntil image cut k s) = qs := by
  change calls h (selfRunUntil image cut k s) = qs
  rw [← Nat.sub_add_cancel room,a (k-n),empty h run last,List.append_nil]

end TracePrefix

variable {h : Hash} {v s t : MachineState} {l : Layer} {qs : List Query}
    {n k r : ℕ} {pairs : Lower.Pairs}

theorem through_result (a : TracePrefix h (stop l) s t n qs)
    (inputs : Inputs l r k pairs t) (pc : t.pc = resultPC l)
    (hit : t.getReg .x10 = 1) (room : n ≤ CYCLE_LIMIT) :
    queryTrace h (selfRunUntil image (stop l) CYCLE_LIMIT s) = qs := by
  obtain ⟨u,j,c,go,_,_,out⟩ := PathWindow.after_dispatch inputs pc hit
  exact a.finish go (.inl out.pc) room

theorem clean_tree {L : Type} (f : L → Place) (base i : L) (target : ℕ)
    (addr : Addr) (trace : queryTrace h (run v l target (f base)) = qs)
    (ok : ∀ q ∈ qs, permitted addr q) :
    Clean h addr (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) base l) i) := by
  unfold Clean
  rw [leaf_calls,fromLeaf,calls_bind,calls_pure,List.append_nil,record_calls]
  change ∀ q ∈ queryTrace h (run v l target (f base)), permitted addr q
  rw [trace]
  exact ok

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
