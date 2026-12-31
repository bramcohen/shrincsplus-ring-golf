import VerifierImage2752
import KeyExitPaths
namespace Alias29.U2752.Verifier.Compare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Pk
open Keygen.RootPackets (Pair Nodes Frame PackInput)
set_option autoImplicit false
set_option maxRecDepth 8000
structure Entry (s : MachineState) (p : Pair) (supplied : PublicKey) : Prop where
 pc : s.pc = 12276
 nodes : Nodes s p
 key : KeyExit.Stored s supplied
variable {s t : MachineState} {p : Pair} {supplied : PublicKey}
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
private theorem single {q : Query} {pc tag dst : Word} {k c b o : Nat}
  {post : MachineState → Prop}
  (call : Keygen.RootPackets.Call image s t p q pc tag dst k c) (one : q.blocks = 1)
  (next : ∀ a, Segment image post (writeHash t a) b o) :
  Segment image post s (1 + b) (c + o) := by
 have blocks : (hashInput t).blocks = 1 := by rw [call.input, one]
 rw [← blocks]
 exact .steps call.run (.hash call.op call.mode call.valid next)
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
def finish (key : PublicKey) :
    VerifyStages.Stage image (fun s => ∃ p, Entry s p key) (fun _ => False) 3 :=
 KeyExit.finish (supplied := key) ⟨3, 90, le_rfl, fun _ h => h.elim fun _ e => to_packed e⟩
#print axioms finish
end Alias29.U2752.Verifier.Compare
