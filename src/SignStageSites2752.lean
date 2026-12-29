import SignTargetReplay2752

/-! Reduce the table trace bounds to reachable HASH instructions before the cut.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Uniform2752
open Uniform2752.SignRows (Within within_bind within_pure)
open Uniform2752.GiveUp.Phys (liftD)
open Uniform2752.Digest (Place)
open Alias29.Contest Alias29.SignRetry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

inductive Before (cut : MachineState → Prop) (h : Hash) (z : MachineState) :
    MachineState → Prop where
  | refl : Before cut h z z
  | step {s t : MachineState} {i : Instruction} (pre : Before cut h z s)
      (go : ¬ cut s) (op : fetch image s = some i) (next : ordinaryStep s i = some t) :
      Before cut h z t
  | hash {s : MachineState} (pre : Before cut h z s) (go : ¬ cut s)
      (op : fetch image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (ok : hashArgumentsValid s = true) :
      Before cut h z (writeHash s (h (hashInput s)))

variable {cut : MachineState → Prop} {h : Hash} {z s : MachineState} {A : Set Query}

theorem Before.path (pre : Before cut h z s) : ∃ b, VisitData.Path h z s b := by
  induction pre with
  | refl => exact ⟨0,.refl⟩
  | step _ _ op next ih =>
    obtain ⟨b,prev⟩ := ih
    exact ⟨b,prev.steps (Steps.step op next (Steps.refl _))⟩
  | hash _ _ op mode ok ih =>
    obtain ⟨_,prev⟩ := ih
    exact ⟨_,prev.hash op mode ok⟩

def Sites (cut : MachineState → Prop) (h : Hash) (z : MachineState) (A : Set Query) : Prop :=
  ∀ s, Before cut h z s → ¬ cut s → fetch image s = some (.base .ECALL) →
    s.getReg .x5 = 0 → hashArgumentsValid s = true → hashInput s ∈ A

theorem within_map {α β : Type} {p : OracleComp HashSpec α} (f : α → β)
    (w : Within A h p) : Within A h (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact within_bind p _ w (within_pure _ _ _)

theorem Sites.within (w : Sites cut h z A) (k : ℕ) (pre : Before cut h z s) :
    Within A h (selfRunUntil image cut k s) := by
  induction k generalizing s with
  | zero => exact within_pure _ _ _
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact within_pure _ _ _
    · rename_i go
      split
      · exact within_pure _ _ _
      · rename_i op
        split
        · rename_i test
          simp only [Bool.and_eq_true, decide_eq_true_eq] at test
          apply within_bind
          · exact show hashInput s ∈ A ∧ True from ⟨w s pre go op test.1 test.2,trivial⟩
          · apply within_map
            exact ih (pre.hash go op test.1 test.2)
        · exact within_pure _ _ _
      · rename_i i _ op
        split
        · exact within_pure _ _ _
        · rename_i t next
          exact within_map _ (ih (pre.step go op next))

theorem within_trace {α : Type} {p : OracleComp HashSpec α} (w : Within A h p) :
    ∀ q ∈ queryTrace h p, q ∈ A := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun q e => absurd e List.not_mem_nil
  | query_bind q k ih =>
    obtain ⟨hq,wk⟩ := (show q ∈ A ∧ Within A h (k (h q)) from w)
    intro x hx
    rcases List.mem_cons.mp (show x ∈ q :: queryTrace h (k (h q)) from hx) with rfl | he
    · exact hq
    · exact ih (h q) wk x he

theorem Sites.trace (w : Sites cut h z A) (k : ℕ) :
    ∀ q ∈ queryTrace h (selfRunUntil image cut k z), q ∈ A :=
  within_trace (w.within k .refl)

theorem packets_of_sites {D : Finset Query} {v : MachineState} {extra : Set D}
    (ht2 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place),
      Sites (stop .ht2) (RetryPrefix.table s x) (start v (0,0,0,p.2.2.2) 0 .ht2)
        (liftD (C s extra ∪ R D 3 p)))
    (ht1 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (t : ℕ),
      Sites (stop .ht1) (RetryPrefix.table s x) (start v (0,0,p.2.2) t .ht1)
        (liftD (C s extra ∪ R D 3 p ∪ R D 2 p)))
    (ht0 : ∀ (x : RetryPrefix.Env D (2^25)) (p : Place) (t : ℕ),
      Sites (stop .ht0) (RetryPrefix.table s x) (start v (0,p.2) t .ht0)
        (liftD (C s extra ∪ R D 3 p ∪ R D 2 p ∪ R D 1 p))) :
    Packets v s extra where
  ht2 x p := (ht2 x p).trace CYCLE_LIMIT
  ht1 x p t := (ht1 x p t).trace CYCLE_LIMIT
  ht0 x p t := (ht0 x p t).trace CYCLE_LIMIT

end
end Alias29.U2752.Signer.Scan.TargetStages
