import FoldRoundPacket
namespace Alias29.U2752.FoldRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
def scratch (k : Nat) (w : Word) :=
 w = slot k 8 ∨ w = slot k 24 ∨ w = slot k 32 ∨ 4160 ≤ w.toNat ∧ w.toNat < 4192
def clobber : List Reg := [.x6, .x7, .x13, .x16, .x17, .x28, .x31]
structure Output (s : MachineState) (p : Address) (st n k : Nat) (x : Node)
  (v : MachineState) (row : Option Word := none) : Prop where
 pc : v.pc = s.pc + 76#64
 node : live v x
 hdr : v.getReg .x13 = p.header (st+1)
 count : v.getReg .x16 = counter row n
 regs : RegsPreserved clobber s v
 mem : ∀ w, ¬ scratch k w → v.getMem w = s.getMem w
variable {im : Image} {s v : MachineState} {p : Address} {st n k : Nat} {x : Node} {t : Pair}
 {row : Option Word}
def reply (s : MachineState) (a : BitVec 256) := writeHash (ready s) a
def updated (s : MachineState) (a : BitVec 256) (row : Option Word := none) :=
 (ending row).st.toState (reply s a) (s.pc + 76#64)
theorem after (hc : CodeAt im s.pc (body row)) (dst : s.getReg .x12 = 4160#64) (a : BitVec 256) :
  Steps im (reply s a) 11 14 (updated s a row) := by
 have sub : CodeAt im (s.pc + 32#64) (answer row) := CodeAt.sub hc 8 11 le_rfl
 have pc : (reply s a).pc = s.pc + 32#64 := by
  change s.pc + 28#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl
 have ptr : (reply s a).getReg .x12 = 4160#64 := dst
 have ok : post.res.obligs (reply s a) := by
  simp only [Result.obligs, post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
  decide
 have indep : allPcIndep (answer row) = true := by
  cases row
  · rfl
  · change allPcIndep (answer (some 0)) = true
    rfl
 have run := symRun_reloc (answer_run row) indep sub _ pc ok
 rw [show (ending row).pc.eval (reply s a) = 4140#64 by rfl,
  bv_reloc_off s.pc 32#64 4140#64 76#64 (by decide)] at run
 exact run
theorem frame (src : s.getReg .x10 = slot k 8) (dst : s.getReg .x12 = 4160#64)
  (a : BitVec 256) (w : Word) (hw : ¬ scratch k w) (row : Option Word := none) :
  (updated s a row).getMem w = s.getMem w := by
 unfold scratch at hw
 have far (q : Word) (lo : 4160 ≤ q.toNat) (hi : q.toNat < 4192) : w ≠ q := by
  rintro rfl
  exact hw (.inr (.inr (.inr ⟨lo, hi⟩)))
 have ptr : (ready s).getReg .x12 = 4160#64 := dst
 rw [updated, SymState.memEq_of_nil rfl, reply, writeHash, MachineState.getMem_setPC, ptr]
 simp only [MachineState.writeWords]
 repeat' rw [MachineState.getMem_setMem_ne]
 · rw [writes src, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
 all_goals exact far _ (by decide) (by decide)
theorem advance (args : Args s p st n x k t row) (a : BitVec 256) :
  Output s p st n k (result a) (updated s a row) row := by
 let u := reply s a
 have dst : (ready s).getReg .x12 = 4160#64 := args.dst
 have answer :
   u.getMem (u.getReg .x12) = a.extractLsb' 0 64 ∧
   u.getMem (u.getReg .x12 + 8#64) = a.extractLsb' 64 64 ∧
   u.getMem (u.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
  rw [show u.getReg .x12 = 4160#64 from dst]
  unfold u reply writeHash
  rw [dst]
  exact ⟨rfl, rfl, rfl⟩
 refine ⟨rfl, ?_, ?_, ?_, ?_, frame (row:=row) args.src args.dst a⟩
 · let q := rv64_remu (u.getMem (u.getReg .x12 + 16#64)) (u.getReg .x29)
   change Represents (u.getMem (u.getReg .x12))
    ((((u.getMem (u.getReg .x12 + 8#64)) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))
    (q >>> (7 : Nat)) (result a)
   unfold q
   rw [answer.1, answer.2.1, answer.2.2, show u.getReg .x29 = 131#64 from args.radix]
   exact result_rep a
 · change s.getReg .x13 + s.getReg .x30 = _
   rw [args.hdr, args.delta, Address.header, Address.header, Nat.succ_mul, ← Nat.add_assoc]
   exact bv_ofNat_add _ _
 · change s.getReg .x16 + decrement row = _
   rw [args.count, counter_step]
 · have before : RegsPreserved clobber s (ready s) := SymState.regsPreserved rfl s _
   have last : RegsPreserved clobber (reply s a) (updated s a row) := SymState.regsPreserved rfl _ _
   intro r hr
   rw [last r hr, reply, writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords,
    before r hr]
#print axioms after
#print axioms frame
#print axioms advance
end Alias29.U2752.FoldRound
