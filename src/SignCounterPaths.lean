import SignCounterBranches
import SignRetrySimulation

/-! A visit prefix can include arbitrary ordinary instructions and HASHes.
On a skip or retry it must preserve the three counters up to the tail.
Only the returning branch has to restore the rest of the loop invariant. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued
open Alias29.SignRetry Alias29.SignRetry.Machine
set_option autoImplicit false

structure Stable (s u : MachineState) : Prop where
  index : u.getReg .x18 = s.getReg .x18
  limit : u.getReg .x19 = s.getReg .x19
  used : u.getReg .x20 = s.getReg .x20

variable {im : Image} {h : Hash} {s u v : MachineState} {n k slots fuel : Nat} {retry : Bool}

theorem Stable.left (same : Stable s u) (live : regs.left slots n k s) :
    regs.left slots n k u := by
  simpa only [Registers.left, regs, same.index, same.limit, same.used] using live

theorem Stable.advance (same : Stable s u) (inc : regs.advance u v retry) :
    regs.advance s v retry := by
  simpa only [Registers.advance, regs, same.index, same.limit, same.used] using inc

/-- `s` is the state at the beginning of the visit and `u` is reached by
the prefix. No counter update or execution cost is assumed here. -/
def Tail (im : Image) (slots n k : Nat) (retry : Bool) (ready : MachineState → Prop)
    (s u : MachineState) : Prop :=
  Stable s u ∧ ∃ back dest tmp, Code im u.pc back dest tmp slots retry ∧
    ∀ v, ¬empty retry n k → Return u v back tmp slots n k retry → ready v

/-- The same instructions give a segment for the cost proof and a path
for a fixed hash. A path forbidding rejection requires a live return. -/
theorem Tail.paths {ready : MachineState → Prop}
    (tail : Tail im slots n k retry ready s u) (fits : slots < 2^64)
    (live : regs.left slots (n+1) (k+1) s) :
    Segment im (fun v => ready v ∧ regs.advance s v retry) u 0 (cycles retry n k) ∧
    ∀ (h : Hash) {allow : Prop}, (empty retry n k → allow) →
      Path h im allow (fun v => ready v ∧ regs.advance s v retry) u := by
  obtain ⟨same, back, dest, tmp, code, next⟩ := tail
  obtain ⟨v, run, last⟩ := code.run (s := u) rfl fits (same.left live)
  unfold cycles
  by_cases done : empty retry n k
  · rw [if_pos done] at last ⊢
    have stop : (v.getReg .x5 = 0 && hashArgumentsValid v) = false := by
      rw [last.mode]
      simp
    exact ⟨.steps run (.stop last.call stop),
      fun _ _ can => .steps run (.stop (can done) last.call stop (fun _ => by rw [last.code]; decide))⟩
  · rw [if_neg done] at last ⊢
    have post := And.intro (next v done last) (same.advance last.advance)
    exact ⟨.steps run (.next post), fun _ _ _ => .steps run (.next post)⟩

/-- The prefix of the scan and the prefix of the paid attempt reserve
the respective tail costs. Neither prefix needs to prove an advance.
Both prefixes must account for all answers and for their own stops. -/
theorem local_of_tails {p : Plan} {ready : MachineState → Prop} (fits : slots < 2^64)
    (exit : ∀ s, ready s →
      ((s.getReg .x19).toNat ≤ (s.getReg .x18).toNat ∨ slots ≤ (s.getReg .x20).toNat) →
      Segment im (fun _ => False) s p.blocks.finish p.ordinary.finish)
    (body : ∀ s, ready s → ∀ n k, regs.left slots (n+1) (k+1) s →
      ∃ a b, a + cycles false n k ≤ p.ordinary.scan ∧ b + cycles true n k ≤ p.ordinary.attempt ∧
        Segment im (fun u => Tail im slots n k false ready s u ∨
          Segment im (Tail im slots n k true ready s) u p.blocks.attempt b) s p.blocks.scan a) :
    Local im p regs slots ready := by
  refine ⟨exit, ?_⟩
  intro s ok lt bound
  let n := (s.getReg regs.limit).toNat - (s.getReg regs.index).toNat - 1
  let k := slots - (s.getReg regs.used).toNat - 1
  have count : regs.left slots (n+1) (k+1) s := by unfold Registers.left n k; omega
  obtain ⟨a, b, scan, attempt, run⟩ := body _ ok n k count
  refine (run.bind (b' := 0) (o' := cycles false n k) ?_).weaken le_rfl scan
  rintro u (tail | paid)
  · exact (tail.paths fits count).1.bind (b' := 0) (o' := 0) fun _ h => .next (.inl h)
  · refine (Segment.next (.inr ?_)).weaken le_rfl (Nat.zero_le _)
    exact (paid.bind (b' := 0) (o' := cycles true n k)
      fun _ tail => (tail.paths fits count).1).weaken le_rfl attempt

variable {S : Type} {step : Visit S Unit} {ready : S → MachineState → Prop}

def Handoff (im : Image) (slots n k : Nat) (ready : S → MachineState → Prop)
    (s : MachineState) (d : Decision S) (u : MachineState) : Prop :=
  Halt im u ∨ match d with
    | .issue => False
    | .skip y => Tail im slots n k false (ready y) s u
    | .retry y => Tail im slots n k true (ready y) s u

/-- An eventually issuing visit sequence cannot take either rejecting
edge. A skip is still possible when only the last rejection slot is left. -/
theorem visits_of_tails (fits : slots < 2^64)
    (body : ∀ n < fuel, ∀ k < slots, ∀ x s, ready x s →
      regs.left slots (n+1) (k+1) s →
      exhausted step (n+1) (k+1) x (fun _ => ()) = false →
      Path h im False (Handoff im slots n k ready s (step n k x ())) s) :
    Visits im h regs fuel slots step ready := by
  intro n hn k hk x s ok count live
  refine (body n hn k hk x s ok count live).bind ?_
  rintro u (good | tail)
  · exact .next (.inl good)
  rw [exhausted] at live
  cases d : step n k x () with
  | issue => simp [d] at tail
  | skip y =>
    rw [d] at tail live
    have can : empty false n k → False := by
      intro stop
      have z : n = 0 := by simpa [empty] using stop
      subst n
      simp [exhausted] at live
    exact ((Tail.paths tail fits count).2 h can).bind fun _ hv => .next (.inr hv)
  | retry y =>
    rw [d] at tail live
    have can : empty true n k → False := by
      rintro (z | ⟨_, z⟩)
      · subst n; simp [exhausted] at live
      · subst k; cases n <;> simp [exhausted] at live
    exact ((Tail.paths tail fits count).2 h can).bind fun _ hv => .next (.inr hv)

#print axioms Tail.paths
#print axioms local_of_tails
#print axioms visits_of_tails
end Alias29.U2752.SignLoop.Counter
