import VerifierImage2752
import KeyExitPaths

/-! The last 79 instructions of the 2,752-byte verifier. From an
ordered pair of top nodes, the verifier computes the same public key
as keygen and halts according to both supplied words. -/

namespace Alias29.U2752.Verifier.Compare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Pk
open Keygen.RootPackets (Pair Nodes Frame PackInput)
set_option autoImplicit false
set_option maxRecDepth 8000

/-- The caller supplies only the ordered limbs and the original public
key. The image itself fixes all three code blocks. -/
structure Entry (s : MachineState) (p : Pair) (supplied : PublicKey) : Prop where
  pc : s.pc = 12276
  nodes : Nodes s p
  key : KeyExit.Stored s supplied

variable {s t : MachineState} {p : Pair} {supplied : PublicKey}

theorem Entry.of_initial (kg sg : Image) (input : ShrincsGolf.Input size .verify)
    (pc : s.pc = 12276) (nodes : Nodes s p)
    (keep : ∀ a : Word, a = 32 ∨ a = 40 →
      s.getMem a = (initialState (submission kg sg image) .verify input).getMem a) :
    Entry s p input.2.1 :=
  ⟨pc, nodes, (KeyExit.Stored.initial (kg := kg) (sg := sg) input valid.1).keep
    (keep 32 (.inl rfl)) (keep 40 (.inr rfl))⟩

private theorem suffix : CodeAt image 12276 compareKey := by
  have sizes := lengths
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sizes
  rcases sizes with ⟨a, b, c, d, e, f, g, h, i⟩
  apply CodeAt.of_append
    (pre := entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner ++ layers ++ top)
    (post := [])
  · rw [List.append_nil]
    rfl
  · simp only [List.length_append, a, b, c, d, e, f, g, h]
    rfl
  · simp only [List.length_append, a, b, c, d, e, f, g, h, i]
    decide

private theorem packets : CodeAt image 12276 Keygen.RootPackets.code :=
  CodeAt.sub suffix 0 35 (by decide)

private theorem packCode : CodeAt image 12416 RootPack.code :=
  CodeAt.sub suffix 35 34 (by decide)

private theorem exitCode : CodeAt image 12552 KeyExit.code :=
  CodeAt.sub suffix 69 10 (by decide)

/-- The HASH scratch space and then the two packing stores leave both
words of the supplied key unchanged. -/
private theorem packed {z : BitVec 256} (key : KeyExit.Stored s supplied)
    (pc : t.pc = 12416) (args : PackInput t p z) (frame : Frame s t) :
    ∃ u, Steps image t 34 49 u ∧ KeyExit.Ready image (pkRootOf p z) supplied u := by
  obtain ⟨u, st, here, out, _, mem⟩ :=
    RootPack.run packCode t p z pc args.dst args.sum args.five args.answer
  refine ⟨u, st, ⟨?_, key.keep ?_ ?_, KeyExit.Packed.of_output out.ptr out.low out.high⟩⟩
  · rw [here]
    exact exitCode
  · exact (mem 32 (by decide) (by decide)).trans (frame.mem 32 (by decide))
  · exact (mem 40 (by decide) (by decide)).trans (frame.mem 40 (by decide))

/-- The first 78 instructions include the three one-block packets, the
34-instruction packer and the nine instructions setting up HALT. -/
theorem Entry.before_halt (e : Entry s p supplied) :
    SimRun image s (root p) 78 (fun t pk c =>
      c = ⟨78, 489, 3, 3⟩ ∧ ∃ u, KeyExit.Done image u t 9 pk supplied ∧
        KeyExit.Stored u supplied) := by
  refine SimRun.then_steps_var (M := 43) (Keygen.RootPackets.run packets e.pc e.nodes) ?_
  rintro t _ _ ⟨pc, frame, rfl, z, args, rfl⟩ _
  obtain ⟨u, st, ready⟩ := packed e.key pc args frame
  obtain ⟨v, done⟩ := KeyExit.run ready.here ready.key ready.buf
  exact ⟨_, _, v, le_rfl, st.trans done.steps, rfl, u, done, ready.key⟩

/-- Exact result at the final instruction, for the key computed by
the same three queries as in key generation. -/
structure Outcome (supplied : PublicKey) (r : Execution) (computed : PublicKey)
    (blocks calls : Nat) : Prop where
  result : r.exit = if computed = supplied then .success else .failure
  status : r.state.getReg .x10 = if computed = supplied then 0 else 1
  key : KeyExit.Stored r.state supplied
  cycles : r.cycles = 490
  compressions : r.compressions = 3
  charged : blocks = 3
  queries : calls = 3

theorem Entry.sim (e : Entry s p supplied) {fuel : Nat} (room : 79 ≤ fuel) :
    ExecSim (Outcome supplied) (Riscv.execute image fuel s) (root p) := by
  refine e.before_halt.halt room ?_
  rintro t pk _ ⟨rfl, u, done, key⟩ _
  refine ⟨done.halt, done.mode, ?_, done.status,
    key.keep (done.mem 32) (done.mem 40), rfl, rfl, rfl, rfl⟩
  change (if t.getReg .x10 = 0 then Exit.success else .failure) = _
  rw [done.status]
  split <;> rfl

/-- Both success and mismatch halt at the same cost. The number of
calls here counts the machine's own oracle requests. -/
theorem Entry.execute (e : Entry s p supplied) (h : Hash) (fuel : Nat) :
    let exec := Riscv.execute image (fuel + 79) s
    Outcome supplied (evalWithAnswerFn h exec) (evalWithAnswerFn h (root p))
      (ShrincsGolfCandidate.S2795.Scheme.compBlocks h exec) (hashCalls h exec) := by
  have sim := e.sim (fuel := fuel + 79) (by omega)
  dsimp only
  rw [sim.compBlocks_eq, sim.hashCalls_eq]
  exact sim.eval h

/-- With just one fewer instruction, the verifier is still waiting
at HALT. This makes the 79-instruction bound tight. -/
theorem Entry.at_78 (e : Entry s p supplied) (h : Hash) :
    let r := evalWithAnswerFn h (Riscv.execute image 78 s)
    r.exit = .unfinished ∧ r.cycles = 489 ∧ r.compressions = 3 ∧
      fetch image r.state = some (.base .ECALL) ∧ r.state.getReg .x5 = 1 := by
  have sim : ExecSim (fun r (_ : PublicKey) _ _ =>
      r.exit = .unfinished ∧ r.cycles = 489 ∧ r.compressions = 3 ∧
        fetch image r.state = some (.base .ECALL) ∧ r.state.getReg .x5 = 1)
      (Riscv.execute image 78 s) (root p >>= pure) := by
    apply e.before_halt 78 le_rfl pure
    rintro _ _ _ ⟨⟨rfl, _, done, _⟩, _⟩ _
    exact .pure ⟨rfl, rfl, rfl, done.halt, done.mode⟩
  exact sim.eval h

private theorem single {q : Query} {pc tag dst : Word} {k c b o : Nat}
    {post : MachineState → Prop}
    (call : Keygen.RootPackets.Call image s t p q pc tag dst k c) (one : q.blocks = 1)
    (next : ∀ a, Segment image post (writeHash t a) b o) :
    Segment image post s (1 + b) (c + o) := by
  have blocks : (hashInput t).blocks = 1 := by rw [call.input, one]
  rw [← blocks]
  exact .steps call.run (.hash call.op call.mode call.valid next)

/-- For every sequence of replies, the calls use 41 ordinary cycles
and three blocks. Packing adds 49 ordinary cycles. -/
private theorem to_packed (e : Entry s p supplied) :
    Segment image (fun u => ∃ pk, KeyExit.Ready image pk supplied u) s 3 90 := by
  obtain ⟨_, first⟩ := Keygen.RootPackets.merge_call packets e.pc e.nodes
  refine single first rfl (b := 2) (o := 56) ?_
  intro a
  obtain ⟨pc0, old0, frame0⟩ := first.reply a
  obtain ⟨_, second⟩ := Keygen.RootPackets.repeat0_call packets pc0 old0
  refine single second rfl (b := 1) (o := 53) ?_
  intro b
  obtain ⟨pc1, old1, frame1⟩ := second.reply b
  obtain ⟨_, third⟩ := Keygen.RootPackets.repeat1_call packets pc1 old1
  refine single third rfl (b := 0) (o := 49) ?_
  intro z
  obtain ⟨pc2, args, frame2⟩ := third.pack z
  obtain ⟨_, st, ready⟩ := packed e.key pc2 args (frame0.trans (frame1.trans frame2))
  exact .steps st (.next ⟨_, ready⟩)

/-- Witness for the last field of `VerifyStages.Tail` once the top
routine supplies the ordered nodes and retains the public key. -/
def finish (key : PublicKey) :
    VerifyStages.Stage image (fun s => ∃ p, Entry s p key) (fun _ => False) 3 :=
  KeyExit.finish (supplied := key) ⟨3, 90, le_rfl, fun _ h => h.elim fun _ e => to_packed e⟩

/-- A fuel cutoff at any point also respects the cost split. -/
theorem Entry.within (e : Entry s p supplied) : Segment.Within image s 3 100 :=
  ((finish supplied).run s ⟨p, e⟩).sound

end Alias29.U2752.Verifier.Compare
