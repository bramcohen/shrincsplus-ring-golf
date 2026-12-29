import SignLogTipVacant2752

/-! See docs/reduction/SignLogTipReply2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v z : MachineState} {l : Layer} {a : BitVec 256} {h : Hash} {im : Image}

def storeBlocks : Layer → Walk.Blocks
  | .ht0 =>
    [(0x3b44,[0x00426403,0x00d43023,0x00f43423,0x01142823,0x01242a23,0x01426483,0x00c4e483,
              0xfff00813,0x02987833,0x00180813,0x02987833,0x02e80833,0x0296f9b3,0x01380833,
              0x02987833,0x01042c23,0x00042e23,0x00026803,0x02880663,0x00083983,0x00d99e63,
              0x00883983,0x00f99a63]),
     (0x3bb0,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xdc038ee3,0xfff38813]),
     (0x399c,[0x00020493])]
  | .ht1 =>
    [(0x4658,[0x00426403,0x00d43023,0x00f43423,0x01142823,0x01242a23,0x01426483,0x00c4e483,
              0xfff00813,0x02987833,0x00180813,0x02987833,0x02e80833,0x0296f9b3,0x01380833,
              0x02987833,0x01042c23,0x00042e23,0x00026803,0x02880663,0x00083983,0x00d99e63,
              0x00883983,0x00f99a63]),
     (0x46c4,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xd8038ee3,0xfff38813]),
     (0x4470,[0x00020493])]
  | .ht2 =>
    [(0x515c,[0x00426403,0x00d43023,0x00f43423,0x01142823,0x01242a23,0x01426483,0x00c4e483,
              0xfff00813,0x02987833,0x00180813,0x02987833,0x02e80833,0x0296f9b3,0x01380833,
              0x02987833,0x01042c23,0x00042e23,0x00026803,0x02880663,0x00083983,0x00d99e63,
              0x00883983,0x00f99a63]),
     (0x51c8,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xd8038ee3,0xfff38813]),
     (0x4f74,[0x00020493])]

theorem stores_old (l : Layer) : Walk.Placed Signer.image (storeBlocks l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem stores_new (l : Layer) : Walk.Placed image (storeBlocks l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem save_at {node dest : Word} (code : Walk.Placed im (storeBlocks l))
    (vacant : Tip.Vacant l node dest a t) :
    ∃ v k, Steps im t k (k+15) v ∧ Quiet im (stop l) t v k ∧ k ≤ 23 ∧
      Tip.SavedAt l node dest a t v := by
  obtain ⟨v,k,run,cap,done⟩ := vacant.save
  have test : Walk.test (storeBlocks l) 23 t.pc := by
    rw [vacant.parsed.pc]
    cases l <;> decide +kernel
  obtain ⟨steps,q⟩ := Walk.transfer l (stores_old l) code test run cap
  exact ⟨v,k,steps,q,cap,done⟩

theorem saved_frame {node dest : Word} (out : Tip.SavedAt l node dest a t v)
    (ptr : 0x70000 ≤ node.toNat ∧ node.toNat < 0xff6000)
    (arena : 0x70000 ≤ dest.toNat ∧ dest.toNat + 32 ≤ 0xff6000) : LowerFrame t v := by
  apply LowerFrame.of_full
  intro x hx
  have band := (away hx).2
  apply out.mem
  · rintro rfl
    omega
  · omega

theorem first_save (h : Hash) (f : LogHeap.First l u v) :
    ∃ t z k, Prefix image h (stop l) v z (31 + Tip.replySteps l + k) ∧
      TracePrefix h (stop l) v z (31 + Tip.replySteps l + k)
        (LowerFrames.Packet.query l u :: extraCalls l (replied l h u v)
          (h (LowerFrames.Packet.query l u))) ∧
      k ≤ 23 ∧ Tip.Landed h l u v t ∧
      Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z ∧
      LowerFrame v z := by
  obtain ⟨pre,trace,_⟩ := packet_run h f
  obtain ⟨t,reply,qs,landed⟩ := land h f
  obtain ⟨z,k,_,q,cap,out⟩ := save_at (stores_new l) (first_vacant landed f)
  obtain ⟨steps,empty⟩ := q.sound h
  have fr : LowerFrame v t :=
    LowerFrame.of_full fun x hx => landed.mem x (away_packet hx)
  have saved : LowerFrame t z := saved_frame out (by cases l <;> decide)
    (by have bound := head_span l; omega)
  refine ⟨t,z,k,(pre.trans reply).trans steps,?_,cap,landed,out,fr.trans saved⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append] using
    (trace.trans qs).trans empty

end Alias29.U2752.SignerLog.Scan.PathWindow
