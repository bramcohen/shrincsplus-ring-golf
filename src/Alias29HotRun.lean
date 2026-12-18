import Alias29HotData
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
set_option maxHeartbeats 120000
set_option maxRecDepth 3000
noncomputable section

theorem preload_mem (s : MachineState) (a : Word) (h : 4192 ≤ a.toNat) :
    (boot.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  change p ∈ [_,_,_,_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro e <;> rw [e] at h <;>
    revert h <;> simp only [Addr.eval] <;> decide

theorem preload_filter {s : MachineState} {f : Filter} (h : Matches s f) :
    Matches (boot.res.toState s) f := by
  obtain ⟨l,r,top,pair⟩ := h
  refine ⟨l,r,?_,?_⟩
  · intro i
    rw [top]
    unfold forbidden
    rw [preload_mem _ _ (maskHigh _ _ (by decide) (by decide))]
  · intro i j
    rw [pair]
    unfold forbidden
    rw [preload_mem _ _ (maskHigh _ _ (by decide) (by decide))]

def query (lo hi m0 m1 m2 m3 i : Word) : Query :=
  Wire.mkQuery 1 (by decide) fun
    | 0 => 3
    | 1 => saltLo lo i
    | 2 => saltHi lo hi i
    | 3 => m0
    | 4 => m1
    | 5 => m2
    | 6 => m3
    | _ => 0

def stream (s : MachineState) := query (s.getReg .x8) (s.getReg .x9)
    (s.getMem 48) (s.getMem 56) (s.getMem 64) (s.getMem 72)

theorem preload_stream (s : MachineState) : message (boot.res.toState s) = stream s := by
  funext i
  unfold message stream query
  congr 1

def Priced (n : Nat) (s t : MachineState) (o : Decision) (c : ExecCost) :=
  ∃ d : ExecCost, Settled n (boot.res.toState s) t d ∧ o = observe t ∧
      c = (ExecCost.mk 29 29 0 0).add d
theorem price {n : Nat} {s t : MachineState} {o : Decision} {c : ExecCost}
    (h : Priced n s t o c) :
    c.calls ≤ n ∧ c.blocks = c.calls ∧ c.steps ≤ 29 + 119*c.calls ∧
      c.cycles ≤ 29 + 248*c.calls := by
  obtain ⟨d,⟨_,⟨hs,hc,hb⟩,hn,_⟩,_,rfl⟩ := h
  simp only [ExecCost.add,Nat.zero_add]
  exact ⟨hn,hb,Nat.add_le_add_left hs _,Nat.add_le_add_left hc _⟩

theorem full (n : Nat) (s : MachineState) (f : Filter) (hp : s.pc = initPC)
    (ht : Table s) (hc : At s 16775792 ro) (hm : Matches s f) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s
      (scan (stream s) (fun a => f.pick (answer a)) n (s.getReg .x18))
      (29+119*n) (Priced n s) := by
  obtain ⟨pre,ready⟩ := setup s hp
  have run := selectedRun n _ f ready (setup_header s) (preload_constants hc)
    (preload_table ht) (preload_filter hm) pos he
  rw [preload_stream] at run
  refine (SimRun.steps_then pre run).conseq le_rfl ?_
  rintro t o c ⟨d,⟨hd,ho⟩,_,heq⟩ _
  exact ⟨d,hd,ho,heq⟩
#print axioms full
end
end Alias29.Images.Hot
