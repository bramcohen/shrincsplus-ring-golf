import Alias29StartBlocks
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def salt (s : MachineState) : Query := Wire.mkQuery 1 (by decide) fun
  | 0 => 2
  | 1 => s.getMem 0
  | 2 => s.getMem 8
  | 3 => s.getMem 48
  | 4 => s.getMem 56
  | 5 => s.getMem 64
  | 6 => s.getMem 72
  | _ => 0

theorem input (s : MachineState) : hashInput (st49 s) = salt s := by
  refine hashInput_eq_mkQuery (st49 s) 4096 1 (by decide) _ rfl rfl (by decide) (by decide) ?_
  intro j hj
  change j < 8 at hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  all_goals rfl

def done (s : MachineState) (a : BitVec 256) := st70 (writeHash (st49 s) a)
def stream (s : MachineState) (a : BitVec 256) :=
  Hot.query (a.extractLsb' 0 64) (((a.extractLsb' 64 64) <<< (36 : Nat)) >>> (36 : Nat))
    (s.getMem 48) (s.getMem 56) (s.getMem 64) (s.getMem 72)

theorem outside (s : MachineState) (a : BitVec 256) (x : Word) (hx : x.toNat < 4096 ∨ 4192 ≤ x.toNat) :
    (done s a).getMem x = s.getMem x := by
  have ne (b : Word) (hb : 4096 ≤ b.toNat ∧ b.toNat < 4192) : x ≠ b := by intro h; rw [h] at hx; omega
  have h3 := ne 4160#64 (by decide)
  have h4 := ne 4168#64 (by decide)
  have h5 := ne 4176#64 (by decide)
  have h6 := ne 4184#64 (by decide)
  change (if x == 4184#64 then a.extractLsb' 192 64 else
          if x == 4176#64 then a.extractLsb' 128 64 else
          if x == 4168#64 then a.extractLsb' 64 64 else
          if x == 4160#64 then a.extractLsb' 0 64 else (st49 s).getMem x) = _
  simp only [beq_iff_eq,h3,h4,h5,h6,if_false]
  unfold st49
  apply Result.toState_getMem_frame
  intro p hp
  change p ∈ [_,_,_,_,_,_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply ne <;> simp only [Addr.eval] <;> decide

theorem salt_run (s : MachineState) (hp : s.pc = 4292#64) :
    SimRun Sign.image s (Scheme.hQuery (salt s)) 32
      (fun t a c => t = done s a ∧ c.steps = 32 ∧ c.cycles = 161 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hv := hashArgumentsValid_of (st49 s) 4096 4160 1 rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have first := SimRun.steps_then (run49 s hp True.intro) (SimRun.of_hash (call49 s)
    (show (st49 s).getReg .x5 = 0 by rfl) hv (input s))
  refine SimRun.then_steps_var (M := 11) first ?_
  rintro t a c ⟨d,⟨rfl,rfl⟩,_,rfl⟩ _
  have ho : b70.res.obligs (writeHash (st49 s) a) := by
    have he : (writeHash (st49 s) a).getReg .x12 = 4160#64 := rfl
    simp only [Result.obligs,b70.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,he]
    decide
  exact ⟨11,11,_,le_rfl,run70 _ rfl ho,rfl,rfl,rfl,rfl,rfl⟩
#print axioms salt_run
end Alias29.Images.Startup
