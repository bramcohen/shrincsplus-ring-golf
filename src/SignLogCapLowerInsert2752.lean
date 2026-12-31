import SignLogCapLowerBank2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s : MachineState} {im : Image}
    {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}
    {live next : Word → Prop} {k : Fin 128}

theorem Bank.run (a : Bank s head live ps ends) (site : Site im)
    (cur : Cursor s (head k) 256)
    (node : Node (s.getReg .x8))
    (fits : ((s.getReg .x8).truncate 32).zeroExtend 64 = s.getReg .x8)
    (zero : pointer s (s.getReg .x8+28) = 0)
    (apart : ∀ i, head i ≠ s.getReg .x8+28)
    (unused : ¬live (s.getReg .x8))
    (old : ∀ p, live p → next p) (new : next (s.getReg .x8)) :
    ∃ t n, Steps im s n n t ∧ n ≤ 2560 ∧ Outcome s t (ends k) (ps k) 256 ∧
      ((t.pc = (s.getReg .x1 + 624) &&& ~~~1#64 ∧ t.mem = s.mem) ∨
       (t.pc = (s.getReg .x1 + 44) &&& ~~~1#64 ∧
        Bank t head next (fun i => if i = k then ps k ++ [s.getReg .x8] else ps i)
          (fun i => if i = k then s.getReg .x8 + 28 else ends i))) := by
  obtain ⟨t,n,run,cost,out⟩ := append site (a.chain k) cur
  refine ⟨t,n,run,cost,out,?_⟩
  by_cases ok : Accept s (ps k) 256
  · have space := a.space apart unused
    exact Or.inr ⟨(out.saved ok).1,
      a.insert out ok ⟨node,fits,space k,zero⟩ space old new⟩
  exact Or.inl (out.miss ok)

#print axioms Bank.run
end Alias29.U2752.LogHeads.Append
