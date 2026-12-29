import SignLogHT3LeafBody2752
import SignLogHT3LeafShort2752
import SignLogHT3LeafInstall2752
import SignLogHT3HeapPath2752
import LeafAllCallCaller

/-! See SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Tree (seed128)
open SignerLog (image)
open SignerLog.LeafSeek (Stay short body triples_at)
open SignerLog.HT3Return (Path topCut top_call topWindow window_code)
open Uniform2752.Asked (calls)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

variable {E S : MachineState} {sk : SecretKey} {h : Hash}

def Seek (E S : MachineState) (sk : SecretKey) (h : Hash) : Prop :=
  ∃ L z n, Front E L ∧ Start 0x5808 L (inputLeaves h sk) z ∧
    Path h topCut S z n (calls h (leaves sk)) ∧ n ≤ 31226211 ∧
    FixedSegment image h (Eq z) S 380723 89047476

theorem Seek.arrival (a : Seek E (Signer.Entry.treeState E) sk h) : Arrival E sk h := by
  obtain ⟨L,z,n,f,s,p,_⟩ := a
  exact ⟨L,z,n,f,s,p⟩

theorem seek_of_tree (rc : TopCall.Code image 0x5808)
    (frames : CodeAt image 0x583c HT3.Frames.code) (size : image.code.length = 8006)
    (stay : ∀ a : MachineState, a.pc = 0x5e04 → a.getReg .x11 = 0 →
      Stay Signer.image h a 31165283)
    (pc : S.pc = 0x5808) (ret : S.getReg .x1 = 0x1010)
    (stack : S.getReg .x2 = 0x18d0) (zero : S.getReg .x11 = 0)
    (mem : S.mem = E.mem) (key : readBuffer S 0 32 = sk) : Seek E S sk h := by
  have code := top_call rc
  obtain ⟨a,enter,call⟩ := code.call pc
  have here : a.pc = 0x5e04 := call.pc
  have index := (call.regs .x11 (by decide)).trans zero
  obtain ⟨L,run,out⟩ := LeafAll.tree (s := a) (seed := seed128 sk) .sign here index (call.seed key) h
  have back : L.pc = 0x5808 + 0x10 := by rw [out.pc,call.ra]; rfl
  obtain ⟨u,setup,ports⟩ := code.ports back
  have frameCode : CodeAt topWindow 0x583c HT3.Frames.code := window_code (by decide) frames
  obtain ⟨z,k,c,install,kc,limit,e⟩ := HT3.Frames.run frameCode ports.pc
  have front : Front E L := by
    intro q hq
    exact (LeafAll.call_caller call out hq).trans (congrFun mem q)
  have start := install_start (out.saved.1.trans (call.saved.trans ret))
    (out.saved.2.trans (call.index.trans zero))
    (out.stack.trans ((call.regs _ (by decide)).trans stack)) (triples_at out) ports e
  obtain ⟨first,price1⟩ := short h size enter
  obtain ⟨middle,price2⟩ := body (sk := sk) (stay a here index) run out
  obtain ⟨last,price3⟩ := short h size (setup.trans install)
  refine ⟨L,z,4+31165283+(9+k),front,start,?_,by omega,?_⟩
  · simpa only [List.nil_append,List.append_nil] using (first.trans middle).trans last
  · have toL : FixedSegment image h (Eq L) S (0+380723) (4+88986548) :=
      price1.bind (fun _ eq => eq ▸ price2)
    have combined : FixedSegment image h (Eq z) S (0+380723+0) (4+88986548+(9+c)) :=
      toL.bind (fun _ eq => eq ▸ price3)
    exact combined.weaken (by decide) (by omega)

#print axioms Seek.arrival
#print axioms seek_of_tree
end Alias29.U2752.Top.Mem.SignerHeap
