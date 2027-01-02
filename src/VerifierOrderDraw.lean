import VerifierOrderRead

/-! The two handoffs into the verifier's layer loop. The owner enters
layer zero. The other handoff advances the control row and takes the
loop branch to the next draw. -/
namespace Alias29.U2752.Verifier.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem initAt : CodeAt image 8176 (layers.take 3) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem endAt : CodeAt image 11984 (layers.drop 952) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

theorem drawAt : CodeAt image 8188 draw :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

abbrev initial.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.c 0xfe8700#64), r23 := (.c 0#64) }, [], []⟩, (.c 0x1ffc#64), .fuel, 3, 3⟩
theorem initial : (symRun {} (layers.take 3) 8176 3) = some initial.res := by rfl
abbrev back.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x23) (.c 1#64))
  ⟨⟨{ RegFile.init with r3 := (.c 4#64), r4 := (.bin .add (.reg .x4) (.c 0x110#64)), r23 := e0 }, [], []⟩, (.ite .ltu e0 (.c 4#64) (.c 0x1ffc#64) (.c 0x2ee0#64)), .branch, 4, 4⟩
theorem back : (symRun {} (layers.drop 952) 11984 4) = some back.res := by rfl

def row (l : ℕ) := BitVec.ofNat 64 (rows + 272*l)
def updates : List Reg := [.x3,.x4,.x23]

structure AtDraw (s t : MachineState) (l : ℕ) (p : Pair) : Prop extends PairAt t p where
  pc : t.pc = 8188
  code : CodeAt image t.pc draw
  layer : (t.getReg .x23).toNat = l
  control : t.getReg .x4 = row l
  next : t.getReg .x24 = s.getReg .x24 + 32
  regs : RegsPreserved (changed ++ updates) s t
  mem : ∀ a, t.getMem a = s.getMem a

variable {s t u : MachineState} {p : Pair}

private theorem at_draw (d : Done s t p) {l : ℕ} (pc : u.pc = 8188)
    (layer : (u.getReg .x23).toNat = l) (control : u.getReg .x4 = row l)
    (regs : RegsPreserved updates t u) (mem : ∀ a, u.getMem a = t.getMem a) :
    AtDraw s u l p := by
  refine ⟨d.toPairAt.keep regs (by simp [updates]), pc, pc.symm ▸ drawAt, layer, control,
    (regs _ (by decide)).trans d.next, d.regs.trans regs (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h), fun a => (mem a).trans (d.mem a)⟩

/-- The owner finishes at PC 8176. The first three layer instructions
set x4 and x23 without inspecting the incoming layer state. -/
theorem Done.owner_draw (d : Done s t p) (owner : s.pc = 7896) :
    ∃ u, Steps image t 3 3 u ∧ AtDraw s u 0 p := by
  have pc : t.pc = 8176 := by rw [d.pc, owner]; rfl
  have run := symRun_sound initial initAt t pc trivial
  exact ⟨_, run, at_draw d rfl rfl rfl (SymState.regsPreserved
    (st := initial.res.st) (by decide) t _) (fun _ => rfl)⟩

/-- The final pair in HT0, HT1 or HT2 feeds precisely the next layer.
The layer and row premises are on the state before the record load. -/
theorem Done.next_draw (d : Done s t p) (handoff : s.pc = 11704) (l : Fin 3)
    (layer : (s.getReg .x23).toNat = l.val) (control : s.getReg .x4 = row l.val) :
    ∃ u, Steps image t 4 4 u ∧ AtDraw s u (l.val + 1) p := by
  have pc : t.pc = 11984 := by rw [d.pc, handoff]; rfl
  have run := symRun_sound back endAt t pc trivial
  have index : (t.getReg .x23 + 1#64).toNat = l.val + 1 := by
    rw [BitVec.toNat_add, d.regs .x23 (by decide), layer, show (1#64).toNat = 1 by rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, run, at_draw d ?_ index ?_ (SymState.regsPreserved
    (st := back.res.st) (by decide) t _) (fun _ => rfl)⟩
  · change (if (t.getReg .x23 + 1#64).ult 4#64 then (8188 : Word) else 12000) = _
    apply if_pos
    rw [BitVec.ult, decide_eq_true_eq, index, show (4#64).toNat = 4 by rfl]
    omega
  · change t.getReg .x4 + 272#64 = _
    rw [d.regs .x4 (by decide), control, row, row, Nat.mul_succ, ← Nat.add_assoc,
      BitVec.ofNat_add (rows + 272*l.val) 272]

#print axioms drawAt
#print axioms Done.owner_draw
#print axioms Done.next_draw
end Alias29.U2752.Verifier.Order
