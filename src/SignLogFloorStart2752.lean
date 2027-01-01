import SignLogFloorSpan2752
import SignLogHT3Builder2752
import SignLogRevealWindow2752
import SignEntry2752
import TopCall2752
import Uniform2752KeygenPrefix

/-! The raw tree count transfers one instruction at a time. None of
those instructions can already be at the scan. See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest (calls calls_map)
open SignerLog (image)
open SignerLog.HT3Clear (Within prefix_eq)
open SignerLog.Direct (inside checked valid Windows)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {h : Hash} {n c k a : Nat}

theorem before {im : Image} (live : (evalWithAnswerFn h (Riscv.execute im n s)).exit = .unfinished)
    (le : k ≤ n) : (evalWithAnswerFn h (Riscv.execute im k s)).exit = .unfinished := by
  by_contra stop
  have eq := evaluated_execute_stable im h k s (n-k) stop
  rw [Nat.add_sub_of_le le] at eq
  exact stop ((congrArg Execution.exit eq).symm.trans live)

theorem within_calls (stay : Within h s n)
    (live : (evalWithAnswerFn h (Riscv.execute Signer.image n s)).exit = .unfinished) :
    calls h (Riscv.execute image n s) = calls h (Riscv.execute Signer.image n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev : Within h s n := fun i hi => stay i (by omega)
    have old := before live (Nat.le_succ n)
    have same := prefix_eq prev
    have newLive : (evalWithAnswerFn h (Riscv.execute image n s)).exit = .unfinished := by
      rw [same]; exact old
    rw [raw_split newLive 1,raw_split old 1,same,ih prev old,
      SignerLog.HT3Clear.one (stay n (Nat.lt_succ_self _))]

theorem tree_credit (h : Hash) (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0) :
    (evalWithAnswerFn h (Riscv.execute image 31165283 s)).exit = .unfinished ∧
    380723 ≤ calls h (Riscv.execute image 31165283 s) := by
  let seed := s.getMem 24 ++ s.getMem 16
  obtain ⟨_,run,_⟩ := LeafAll.tree (s := s) (seed := seed) .sign pc zero rfl h
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have live : (evalWithAnswerFn h (Riscv.execute Signer.image 31165283 s)).exit = .unfinished :=
    congrArg Execution.exit cut
  have stay := SignerLog.HT3Builder.within h pc zero
  rw [prefix_eq stay,within_calls stay live]
  obtain ⟨v,_,trace⟩ := Counted.treeSeg (s := s) (seed := seed) .sign pc zero rfl h
  have credit : calls h (Riscv.execute Signer.image 31165283 s) =
      calls h (Riscv.execute Signer.image 0 v) + 380723 := by
    have eq := trace 0
    rw [Nat.zero_add] at eq
    exact eq
  rw [credit]
  exact ⟨live,Nat.le_add_left _ _⟩

/-- One source word per step for the two four-instruction calls. -/
def entryWord (i : Nat) : Windows :=
  [(if i < 4 then 4096+4*i else if i < 8 then 0x5808+4*(i-4) else 0x5e04,1)]

theorem entry_valid : ∀ i : Fin 8, (entryWord i.val).all (valid (checked (entryWord (i.val+1)))) := by
  decide +kernel

theorem entry_away : ∀ i : Fin 8, ¬ inside (entryWord i.val) 0x1238 := by decide

theorem enter {j : Nat} (run : Steps Signer.image s n c t)
    (here : inside (entryWord j) s.pc) (size : j+n = 8) :
    Steps image s n c t ∧
    ∀ k < n, (evalWithAnswerFn h (Riscv.execute image k s)).state.pc ≠ 0x1238 := by
  induction run generalizing j with
  | refl => exact ⟨.refl _,fun _ bad => absurd bad (Nat.not_lt_zero _)⟩
  | @step s u t i n c op step _ ih =>
    have small : j < 8 := by omega
    obtain ⟨same,test⟩ := SignerLog.Direct.fetched (entry_valid ⟨j,small⟩) here op
    have next : inside (entryWord (j+1)) u.pc := by
      unfold checked at test
      split at test
      next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
      next =>
        cases typ : classify i with
        | none => simp [typ] at test
        | some m =>
          rw [typ] at test
          rw [classify_sound typ] at step
          exact SignerLog.Direct.move (m := m) test step
    obtain ⟨tail,away⟩ := ih next (by omega)
    refine ⟨.step same step tail,?_⟩
    intro k hk
    cases k with
    | zero =>
      change s.pc ≠ 0x1238
      intro e
      rw [e] at here
      exact entry_away ⟨j,small⟩ here
    | succ k =>
      rw [evaluated_ordinary_step h k same step]
      exact away k (by omega)

theorem call_entry (h : Hash) (pc : s.pc = 0x1000) :
    ∃ v, Steps image s 8 8 v ∧ v.pc = 0x5e04 ∧ v.getReg .x11 = 0 ∧
      ∀ k < 8, (evalWithAnswerFn h (Riscv.execute image k s)).state.pc ≠ 0x1238 := by
  obtain ⟨v,second,out⟩ := TopCall.signer.call (s := Signer.Entry.treeState s) rfl
  obtain ⟨run,away⟩ := enter (h := h) (j := 0) ((Signer.Entry.call pc).trans second)
    (by rw [pc]; decide) rfl
  exact ⟨v,run,out.pc,(out.regs .x11 (by decide)).trans (by rfl),away⟩

theorem scan_credit (pc : s.pc = 0x1000) (arr : Span h s t a) (scan : t.pc = 0x1238) :
    Span h s t 380723 := by
  obtain ⟨n,live,last,_⟩ := arr
  obtain ⟨v,run,start,zero,away⟩ := call_entry h pc
  have fit : 8 ≤ n := by
    by_contra bad
    exact away n (by omega) ((congrArg MachineState.pc last).trans scan)
  have state := last
  rw [← Nat.sub_add_cancel fit,run.execute,evalWithAnswerFn_map,Execution.charge_state] at state
  have stay := SignerLog.HT3Builder.within h start zero
  have len : 31165283 ≤ n-8 := by
    by_contra bad
    have pre : Within h v (n-8) := fun i hi => stay i (by omega)
    have inside := stay (n-8) (by omega)
    rw [prefix_eq pre] at state
    rw [state] at inside
    unfold SignerLog.HT3Clear.Inside at inside
    rw [scan] at inside
    exact absurd inside (by decide)
  refine ⟨n,live,last,?_⟩
  rw [← Nat.sub_add_cancel fit,run.execute,calls_map]
  obtain ⟨up,paid⟩ := tree_credit h start zero
  have eq := raw_split up (n-8-31165283)
  rw [Nat.add_sub_of_le len] at eq
  rw [eq]
  exact paid.trans (Nat.le_add_right _ _)

#print axioms before
#print axioms within_calls
#print axioms tree_credit
#print axioms entry_valid
#print axioms entry_away
#print axioms enter
#print axioms call_entry
#print axioms scan_credit
end Alias29.U2752.SignFloor
