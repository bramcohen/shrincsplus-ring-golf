import VerifierPathTree

/-! The parent preceding the repeating climb uses the separate leaf
sibling. The packet is identical to the one prepared in the loop, but
there is no cursor increment or loop branch on this edge. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem orderAt : CodeAt image 11064 orderPair :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem packetAt : CodeAt image 11116 Order.beforeHash :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem replyAt : CodeAt image 11212 (parent.drop 37) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

abbrev result.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.c 131#64))
  let e3 : E := (.bin .sll e2 (.c 56#64))
  let e4 : E := (.ld (.reg .x12))
  let e5 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .sll e6 (.c 8#64))
  let e8 : E := (.bin .srl e7 (.c 8#64))
  let e9 : E := (.bin .or e8 e3)
  ⟨⟨{ RegFile.init with r6 := e3, r7 := (.c 131#64), r10 := e4, r11 := e9, r12 := (.c 0#64), r20 := e4, r21 := e9, r28 := (.bin .add (.reg .x28) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x2c00#64), .fuel, 13, 16⟩
theorem result : (symRun {} (parent.drop 37) 11212 13) = some result.res := by rfl

def request (t : MachineState) := Order.packet.res.st.toState t 11208

structure First (s v : MachineState) (a : BitVec 256) : Prop where
  pc : v.pc = 11264
  node : v.getReg .x21 ++ v.getReg .x20 = PathMerge.parent a
  height : v.getReg .x28 = s.getReg .x28 + 1
  index : v.getReg .x22 = s.getReg .x22 >>> 1
  ptr : v.getReg .x24 = s.getReg .x24
  bound : v.getReg .x25 = s.getReg .x25
  control : v.getReg .x4 = s.getReg .x4
  layer : v.getReg .x23 = s.getReg .x23
  kind : v.getReg .x26 = s.getReg .x26
  position : v.getReg .x27 = s.getReg .x27
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → v.getMem w = s.getMem w

variable {s t : MachineState}

private theorem frame (o : Order.ResultAt s t) (a : BitVec 256)
    (w : Word) (hw : w.toNat < 4096 ∨ 4192 ≤ w.toNat) :
    (writeHash (request t) a).getMem w = s.getMem w := by
  have far (v : Word) (lo : 4160 ≤ v.toNat) (hi : v.toNat < 4192) : w ≠ v := by
    rintro rfl
    omega
  rw [writeHash, MachineState.getMem_setPC, show (request t).getReg .x12 = 4160 by rfl]
  simp only [MachineState.writeWords]
  repeat' rw [MachineState.getMem_setMem_ne]
  · have bounds : ∀ kv ∈ Order.packet.res.st.mem,
        4096 ≤ (kv.1.eval t).toNat ∧ (kv.1.eval t).toNat < 4160 := by
      simp [Order.packet.res, Addr.eval]
    rw [← o.mem]
    unfold request
    rw [SymState.toState_getMem]
    apply memEval_frame
    intro kv hk eq
    have := bounds kv hk
    rw [eq] at hw
    omega
  all_goals exact far _ (by decide) (by decide)

/-- The exact query, the destination and the two ordinary traces
on either side of the single HASH at 11208. -/
theorem first_steps (pc : s.pc = 11064) :
    let n := Order.cost (s.getReg .x22) + 23
    ∃ u, Steps image s n n u ∧ fetch image u = some (.base .ECALL) ∧
      u.getReg .x5 = 0 ∧ hashArgumentsValid u = true ∧ u.getReg .x12 = 4160 ∧
      hashInput u = mkQuery 1 le_rfl (Order.words s (Order.children s)) ∧
      ∀ a, ∃ v, Steps image (writeHash u a) 13 16 v ∧ First s v a := by
  obtain ⟨t, run, o⟩ := Order.run (s := s) (im := image) (by rw [pc]; exact orderAt)
  have sub := CodeAt.sub packetAt 0 23 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at sub
  have here : t.pc = 11116 := by rw [o.pc, pc]; rfl
  have setup : Steps image t 23 23 (request t) :=
    symRun_reloc Order.packet rfl sub t here trivial
  refine ⟨_, run.trans setup, (CodeAt.fetch_at packetAt 23 0x73#32 rfl _ rfl).trans decode_ecall,
    rfl, hashArgumentsValid_of _ 4096 4160 1 rfl rfl rfl le_rfl
      (by decide) (by decide) (by decide) (by decide), rfl, ?_, ?_⟩
  · have first : (((t.getReg .x17 <<< 1) ||| t.getReg .x14) <<< 40) |||
        Order.header t = Order.header s := by
      rw [o.left, o.right, Order.header, o.regs .x26 (by decide), o.regs .x22 (by decide),
        o.regs .x28 (by decide)]
      exact BitVec.zero_or
    apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro j hj
    interval_cases j
    exacts [first, o.regs .x27 (by decide), o.lo0, o.hi0, o.lo1, o.hi1, rfl, rfl]
  · intro a
    have valid : result.res.obligs (writeHash (request t) a) := by
      have ptr : (writeHash (request t) a).getReg .x12 = 4160 := rfl
      simp only [Result.obligs, result.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
      decide
    have out := symRun_sound result replyAt _ rfl valid
    exact ⟨_, out, rfl, rfl, congrArg (· + 1) (o.regs .x28 (by decide)),
      congrArg (fun x : Word => x >>> (1 : ℕ)) (o.regs .x22 (by decide)),
      o.regs .x24 (by decide), o.regs .x25 (by decide), o.regs .x4 (by decide),
      o.regs .x23 (by decide), o.regs .x26 (by decide), o.regs .x27 (by decide), frame o a⟩

theorem first (pc : s.pc = 11064) : Segment image (fun v => ∃ a, First s v a) s 1 48 := by
  obtain ⟨u, steps, op, mode, valid, _, eq, next⟩ := first_steps pc
  have hash : Segment image (fun v => ∃ a, First s v a) u ((hashInput u).blocks + 0) 16 := by
    refine .hash op mode valid ?_
    intro a
    obtain ⟨_, out, done⟩ := next a
    exact .steps out (.next ⟨a, done⟩)
  rw [eq] at hash
  exact (Segment.steps steps hash).weaken le_rfl (by unfold Order.cost; split <;> decide)

#print axioms first_steps
#print axioms first
end Alias29.U2752.Verifier.PathBudget
