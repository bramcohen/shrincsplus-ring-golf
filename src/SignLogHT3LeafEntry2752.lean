import SignLogHT3HeapWalk2752
import Top2752InitialSeek
import SignLogHT3LeafBody2752
import SignLogHT3LeafShort2752
import SignLogHT3HeapPath2752
import LeafAllCallCaller
import SignLogHT3Builder2752
import SignLogTopCallCode
import SignLogTopFramesCode
import SignLogImage2752

set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images
private theorem init_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => rfl
  | .join _ l r => by
    rw [St.init, St.twins, init_twins l, init_twins r]
    rfl

theorem install_start {s u z : MachineState} {ls : List Leaf}
    (link : s.getMem 0xb2000 = 0x1010) (index : s.getMem 0xb2008 = 0)
    (sp : s.getReg .x2 = 0x18d0)
    (leaves : ∀ i, i < 412 → Signer.HT3Marks.Triple s i ((triples ls).getD i default))
    (p : TopCall.Ports 0x5808 s u) (e : HT3.Frames.Exit 0x583c u z) :
    Start 0x5808 s (triples ls) z := by
  have fields := e.heap.readback
  have ports : TopHash.Ports z :=
    ⟨(e.kept .x5 (by decide)).trans p.mode, (e.kept .x10 (by decide)).trans p.src,
      (e.kept .x11 (by decide)).trans p.size, (e.kept .x12 (by decide)).trans p.dst, e.radix⟩
  have same : ∀ a : Word, 0x2060 ≤ a.toNat → a.toNat < 0x92000 → z.getMem a = s.getMem a := by
    intro a lo hi
    exact (e.heap.outside a (.inl (by unfold HT3.Frames.base; omega))).trans
      (p.frame a (by rintro rfl; exact absurd hi (by decide))
        (by rintro rfl; exact absurd lo (by decide)))
  have ctx : Ctx z (triples ls) := by
    refine ⟨ports, e.start, e.batch, (e.heap.outside _ (by decide)).trans (p.packet.trans index),
      fun i lo hi => static_of_fields hi (fields i lo hi), ?_⟩
    intro j lo hi
    have small := leafOf_lt lo hi
    exact leaf_keep small same (leaves _ small)
  have sv := p.saved link
  have saved : TopCall.Saved z 0x1010 :=
    ⟨(e.kept .x3 (by decide)).trans sv.ctrl, (e.heap.outside _ (by decide)).trans sv.link⟩
  have rep (S : Shape) (w : Wf S) : Rep z S (St.init S) := by
    apply Rep.init
    intro i hi
    obtain ⟨lo, hi'⟩ := wf_nodes S w i hi
    exact fields_words hi' (fields i (by omega) hi')
  have root := fields_words (by decide : 1 < 824) (fields 1 le_rfl (by decide))
  have cursor (l r : Shape) : Cursor z 1 (St.init l) (St.init r) 0 [] :=
    ⟨by rw [init_es]; rfl, by rw [init_es]; rfl, .inl ⟨root.cur, rfl, root.step⟩⟩
  have twins (l r : Shape) :
      z.getReg .x26 = twinWord ((St.init l).twins || (St.init r).twins || false) := by
    rw [init_twins, init_twins]
    exact e.saved
  have caller : HT3.Launch.CallerFrame s z := by
    intro a ha
    unfold HT3.Launch.CallerAddr at ha
    refine (e.heap.outside a (by unfold HT3.Frames.base; omega)).trans (p.frame a ?_ ?_)
    · rintro rfl; exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
  have bank : ∀ a : Word, 0x800000 ≤ a.toNat → z.getMem a = s.getMem a := by
    intro a ha
    refine (e.heap.outside a (.inr (by unfold HT3.Frames.base; omega))).trans (p.frame a ?_ ?_)
    · rintro rfl; exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
  exact ⟨⟨e.pc,e.root,ctx,rep _ root_kids.wl,rep _ root_kids.wr,cursor _ _,twins _ _,.inl rfl⟩,
    e.last,fun i lo hi => output_of_fields (by omega) (fields i lo (by omega)),saved,
    (e.kept .x2 (by decide)).trans ((p.regs _ (by decide)).trans sp),caller,bank⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Tree (seed128)
open SignerLog (image)
open SignerLog.LeafSeek (Stay short body triples_at)
open SignerLog.HT3Return (Path topCut top_call topWindow window_code)
open Uniform2752.Asked (calls)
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image sub top_call_code top_frames_code code_length)
open SignerLog.LeafSeek (Stay)
open Signer.Entry (treeState)
theorem leaf_stays (h : Hash) (a : MachineState) (pc : a.pc = 0x5e04)
    (z : a.getReg .x11 = 0) : Stay Signer.image h a 31165283 := by
  intro j hj
  have inside := SignerLog.HT3Builder.within h pc z j hj
  refine ⟨SignerLog.HT3Clear.fetch_eq inside,?_,?_⟩
  · have lo := inside.1
    intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · have lo := inside.1
    rintro (eq|eq) <;> rw [eq] at lo <;> exact absurd lo (by decide)

theorem seek_loaded {E : MachineState} {sk : SecretKey} (h : Hash)
    (stay : ∀ (a : MachineState), a.pc = 0x5e04 → a.getReg .x11 = 0 →
      Stay Signer.image h a 31165283) (key : readBuffer E 0 32 = sk) :
    Seek E (treeState E) sk h :=
  seek_of_tree (E := E) (S := treeState E) top_call_code top_frames_code code_length stay
    rfl rfl rfl rfl rfl key

theorem signer_seek (sk : SecretKey) (m : Message) (h : Hash) :
    Seek (initialState sub .sign (sk,m)) (treeState (initialState sub .sign (sk,m))) sk h := by
  have init := loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
    .sign (sk,m) SignerLog.size_lt_limit
  have reads : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) := init.inputs
  exact seek_loaded h (leaf_stays h) (Prod.mk.inj reads).1
end
#print axioms install_start
#print axioms leaf_stays
#print axioms signer_seek
end Alias29.U2752.Top.Mem.SignerHeap
