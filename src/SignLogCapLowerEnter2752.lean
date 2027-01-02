import SignLogCapLowerBank2752
import SignLogHeadEntry2752

namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {s : MachineState} {im : Image}
    {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}
    {live next : Word → Prop} {k : Fin 128}

theorem Bank.enter (a : Bank s head live ps ends) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true) (near : parent s = s.getReg .x6)
    (slot : bucket s = head k)
    (node : Node (s.getReg .x8))
    (fits : ((s.getReg .x8).truncate 32).zeroExtend 64 = s.getReg .x8)
    (zero : pointer s (s.getReg .x8+28) = 0)
    (apart : ∀ i, head i ≠ s.getReg .x8+28)
    (unused : ¬live (s.getReg .x8))
    (old : ∀ p, live p → next p) (new : next (s.getReg .x8)) :
    ∃ t n, Steps SignerLog.image s n n t ∧ n ≤ 2567 ∧ Outcome (loaded s) t (ends k) (ps k) 256 ∧
      ((t.pc = (s.getReg .x1 + 624) &&& ~~~1#64 ∧ t.mem = s.mem) ∨
       (t.pc = (s.getReg .x1 + 44) &&& ~~~1#64 ∧
        t.mem = (s.setWord32 (ends k) ((s.getReg .x8).truncate 32)).mem ∧
        Bank t head next (fun i => if i = k then ps k ++ [s.getReg .x8] else ps i)
          (fun i => if i = k then s.getReg .x8 + 28 else ends i))) := by
  have chain := a.chain k
  rw [← slot] at chain
  obtain ⟨t,n,run,cost,out⟩ := indexed entrySite appendSite pc valid limit near chain
  have b : Bank (loaded s) head live ps ends :=
    ⟨fun i => (a.chain i).keep rfl,a.distinct,a.used⟩
  refine ⟨t,n,run,cost,out,?_⟩
  by_cases ok : Accept (loaded s) (ps k) 256
  · have space := a.space apart unused
    exact Or.inr ⟨(out.saved ok).1,(out.saved ok).2,
      b.insert out ok ⟨node,fits,space k,zero⟩ space old new⟩
  exact Or.inl (out.miss ok)
end

end Alias29.U2752.LogHeads.Append
