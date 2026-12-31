import SignLogOwnerReturn2752
import SignLogIssueStages2752

/-! The owner stop comparison for any image retaining the checked
dispatch, opening, pack and final status windows. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u v : MachineState} {h : Hash} {i j b : ℕ}

abbrev TailCode (im : Image) := CodeAt im 0x74ac
    [0x00051463,0xebdf906f,0x00000513,0x00100293,0x00000073]

theorem checked_on (code : TailCode im) (pc : s.pc = 0x74ac) :
    Prefix im h ownerStop s (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) 1 := by
  have op : fetch im s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  apply Prefix.ordinary (by unfold ownerStop; rw [pc]; decide) op
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
  simp only [CmpOp.eval, bne_iff_ne, show s.getReg .x0 = 0 from rfl]
  rfl

theorem packed_on (code : TailCode im) (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    Prefix im h ownerStop s (packedState s) 3 := by
  have test := checked_on code (h := h) pc
  rw [if_pos ok] at test
  let u := s.setPC 0x74b4
  let v := (s.setReg .x10 0).setPC 0x74b8
  have op : fetch im u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch_at code 2 _ rfl u rfl).trans rfl
  have mode : fetch im v = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at code 3 _ rfl v rfl).trans rfl
  have first : Prefix im h ownerStop u v 1 :=
    Prefix.ordinary (by change ¬ ((0x74b4 : Word) = 0x8ce8 ∨ (0x74b4 : Word) = 0x136c); decide) op rfl
  have last : Prefix im h ownerStop v (packedState s) 1 :=
    Prefix.ordinary (by change ¬ ((0x74b8 : Word) = 0x8ce8 ∨ (0x74b8 : Word) = 0x136c); decide) mode rfl
  exact (test.trans first).trans last

theorem packed_fetch (code : TailCode im) (s : MachineState) :
    fetch im (packedState s) = some (.base .ECALL) :=
  (CodeAt.fetch_at code 4 _ rfl _ rfl).trans rfl

theorem Typed.end_at (shared : Layout im) (tail : TailCode im) (good : Typed u)
    (path : Prefix im h ownerStop s u i) (room : i+84845 ≤ CYCLE_LIMIT) :
    ∃ x, (observe im h ownerStop CYCLE_LIMIT s).1 = packedState x ∧
      (observe im h ownerStop CYCLE_LIMIT s).2 ≤ i+84845 := by
  obtain ⟨x,n,px,limit,pc,ok⟩ := Typed.path shared good h
  have run := (path.trans px).trans (packed_on tail pc ok)
  have atEnd : Endpoint im ownerStop (packedState x) := Or.inr ⟨packed_fetch tail x,rfl⟩
  have final := run.finish atEnd (show i+n+3 ≤ CYCLE_LIMIT by omega)
  rw [final]
  exact ⟨x,rfl,by dsimp only; omega⟩

theorem Typed.finish (shared : Layout im) (tail : TailCode im)
    (a : Typed u) (a' : Typed v)
    (left : Prefix im h ownerStop s u i) (right : Prefix im h ownerStop t v j)
    (cost : i+84845 ≤ b) (small : b ≤ CYCLE_LIMIT) (room : j+84845 ≤ CYCLE_LIMIT) :
    Finish (observe im h ownerStop CYCLE_LIMIT s).1 (observe im h ownerStop CYCLE_LIMIT t).1 ∧
      (observe im h ownerStop CYCLE_LIMIT s).2 ≤ b := by
  obtain ⟨x,px,bx⟩ := Typed.end_at shared tail a left (cost.trans small)
  obtain ⟨y,py,_⟩ := Typed.end_at shared tail a' right room
  rw [px,py]
  exact ⟨⟨rfl,rfl,rfl⟩,bx.trans cost⟩

#print axioms checked_on
#print axioms packed_on
#print axioms packed_fetch
#print axioms Typed.end_at
#print axioms Typed.finish
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
