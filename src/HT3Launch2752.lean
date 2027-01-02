import SignHT3LegacyCode2752
import HT3FirstReturn2752
import LeafTreeCall

/-! The first query after the leaf builder is evaluated under the
same answer function. Track the endpoint that feeds each packet
word, together with the restored parent state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open FirstEntry (words Back Parent Stored)
open LeafMark (Mode Runs triples)
open LeafAll (Returned Chain)
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {m : Mode} {h : Hash} {s t u v : MachineState} {seed : BitVec 128}

def seek : Mode → Word | .keygen => 0x137c | .sign => 0x5a3c

theorem mode_seek (m : Mode) : CodeAt m.image (seek m) TopSeek.code := by
  cases m with | keygen => exact TopSeek.keygen | sign => exact TopSeek.signer

theorem mode_twins (m : Mode) : CodeAt m.image (seek m + 0x238) TopTwins.code := by
  cases m with | keygen => exact TopTwins.keygen | sign => exact TopTwins.signerLegacy

def answer (h : Hash) (s : MachineState) := h (TopHash.packet (words s))

theorem follow (m : Mode) (h : Hash) (pc : s.pc = LeafAll.caller m + 0x10) :
    ∃ t i j, Runs m h s t i j 1 ∧ Back (seek m) s t (answer h s) ⟨i,j,1,1⟩ := by
  have sim : ∃ i j, i ≤ 61149 ∧ j ≤ 61296 ∧
      SimRun m.image s (hQuery (TopHash.packet (words s))) i
        (fun u a cost => (u.pc = seek m + 0x238 ∧ Stored s u a) ∧ cost = ⟨i,j,1,1⟩) := by
    cases m with
    | keygen => exact FirstEntry.exact_run TopCall.keygen pc TopHash.keygen Frames.keygen_firstTip
    | sign => exact FirstEntry.exact_run TopCall.signer pc TopHash.signerLegacy Frames.signer_firstTip
  obtain ⟨i,j,hi,hj,run⟩ := sim
  obtain ⟨u,path,here,stored⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩) (P := fun u a => u.pc = seek m + 0x238 ∧ Stored s u a) run h
  obtain ⟨t,k,steps,le,atSeek,done⟩ := FirstEntry.resume (mode_twins m) (mode_seek m)
    (by cases m <;> rfl) here stored
  refine ⟨t,i+k,j+k,LeafAll.join (m:=m) (h:=h) (a:=i) (b:=j) (c:=1) path
    (LeafAll.steps steps),atSeek,⟨u,?_,done⟩,?_,?_,rfl,rfl⟩
  · exact stored
  · change i+k ≤ 61178
    omega
  · change j+k ≤ 61325
    omega

structure Source (m : Mode) (h : Hash) (s : MachineState) (i : Nat)
    (last : MachineState) : Prop where
  chain : ∃ a v, Chain m h a last 0 (LeafAll.digits 0) (19+i) v
  lo : s.getMem (triples 0 + BitVec.ofNat 64 (8*(3*i))) = last.getReg .x13
  mid : s.getMem (triples 0 + BitVec.ofNat 64 (8*(3*i+1))) = last.getReg .x14
  hi : s.getMem (triples 0 + BitVec.ofNat 64 (8*(3*i+2))) = last.getReg .x15

theorem source (d : Returned m h seed s t) (i : Nat) (hi : i < 3) :
    ∃ last, Source m h t i last := by
  obtain ⟨a,b,out,copy⟩ := d.written 0 (by decide)
  obtain ⟨input,last,v,chain,lo,mid,upper⟩ := out.exported i hi
  exact ⟨_,⟨input,v,chain⟩,(copy _ (show 3*i < 9 by omega)).trans lo,
    (copy _ (show 3*i+1 < 9 by omega)).trans mid,
    (copy _ (show 3*i+2 < 9 by omega)).trans upper⟩

def payload (x y z : MachineState) : Nat → Word
  | 0 => 0x3100 ||| (x.getReg .x15 <<< (40 : Nat)) |||
      (y.getReg .x15 <<< (41 : Nat)) ||| (z.getReg .x15 <<< (42 : Nat))
  | 1 => 0
  | 2 => x.getReg .x13
  | 3 => x.getReg .x14
  | 4 => y.getReg .x13
  | 5 => y.getReg .x14
  | 6 => z.getReg .x13
  | 7 => z.getReg .x14
  | _ => 0

theorem payload_eq (d : Returned m h seed s t) (index : s.getMem 0xb2008 = 0) :
    ∃ x y z, Source m h t 0 x ∧ Source m h t 1 y ∧ Source m h t 2 z ∧
      words t = payload x y z := by
  obtain ⟨x,a⟩ := source d 0 (by decide)
  obtain ⟨y,b⟩ := source d 1 (by decide)
  obtain ⟨z,c⟩ := source d 2 (by decide)
  refine ⟨x,y,z,a,b,c,?_⟩
  funext i
  match i with
  | 0 =>
    change 0x3100 ||| (t.getMem (triples 0 + BitVec.ofNat 64 (8*(3*0+2))) <<< (40 : Nat)) |||
      (t.getMem (triples 0 + BitVec.ofNat 64 (8*(3*1+2))) <<< (41 : Nat)) |||
      (t.getMem (triples 0 + BitVec.ofNat 64 (8*(3*2+2))) <<< (42 : Nat)) = _
    rw [a.hi,b.hi,c.hi]
    rfl
  | 1 => exact d.saved.2.trans index
  | 2 => exact a.lo
  | 3 => exact a.mid
  | 4 => exact b.lo
  | 5 => exact b.mid
  | 6 => exact c.lo
  | 7 => exact c.mid
  | _+8 => rfl

/-- The entry at parent 256 retains the first saved record and
restores the caller's stack and return link. -/
structure Loaded (m : Mode) (h : Hash) (seed : BitVec 128) (ra sp : Word)
    (w : MachineState) : Prop where
  pc : w.pc = seek m
  stack : w.getReg .x2 = sp
  link : w.getMem 0xb2000 = ra
  trace : ∃ s t u x y z, Returned m h seed s t ∧
    Source m h t 0 x ∧ Source m h t 1 y ∧ Source m h t 2 z ∧
    words t = payload x y z ∧
    Stored t u (h (TopHash.packet (payload x y z))) ∧ Parent u w

variable {ra sp : Word}

theorem carry (d : Returned m h seed s t)
    (link : s.getReg .x1 = LeafAll.caller m + 0x10)
    (stack : s.getReg .x2 = sp) (saved : s.getMem 0xb2000 = ra)
    (index : s.getMem 0xb2008 = 0) :
    ∃ w i j, Runs m h t w i j 1 ∧ i ≤ 61178 ∧ j ≤ 61325 ∧ Loaded m h seed ra sp w := by
  have pc : t.pc = LeafAll.caller m + 0x10 := by rw [d.pc,link]; cases m <;> rfl
  obtain ⟨w,i,j,r,here,⟨u,record,done⟩,hi,hj,_,_⟩ := follow m h pc
  obtain ⟨x,y,z,hx,hy,hz,same⟩ := payload_eq d index
  have key := (done.keep 0xb2000 (by decide) (by decide)).trans
    (record.link.trans (d.saved.1.trans saved))
  refine ⟨w,i,j,r,hi,hj,here,done.stack.trans (record.stack.trans (d.stack.trans stack)),
    key,s,t,u,x,y,z,d,hx,hy,hz,same,?_,done⟩
  rw [← same]
  exact record

theorem keygen (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ w i j, Runs .keygen h s w i j 380724 ∧ i ≤ 29276477 ∧ j ≤ 87096653 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) w := by
  obtain ⟨u,v,entry,inv,out,saved,index,zero⟩ := TopCall.keygen_leaves sg vf sk
  obtain ⟨t,r,all⟩ := LeafAll.tree .keygen out.pc zero (out.seed inv.key) h
  obtain ⟨w,i,j,path,hi,hj,done⟩ :=
    carry all out.ra ((out.regs _ (by decide)).trans inv.sp) saved index
  refine ⟨_,_,_,LeafAll.join (LeafAll.join (LeafAll.steps (m:=.keygen) entry) r) path,
    ?_,?_,done⟩
  · change 12 + 29215287 + i ≤ 29276477
    omega
  · change 12 + 87035316 + j ≤ 87096653
    omega

theorem signer {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, Runs .sign h s w i j 380724 ∧ i ≤ 31226465 ∧ j ≤ 89047877 ∧
      Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w := by
  obtain ⟨v,entry,out⟩ := TopCall.signer.call pc
  obtain ⟨t,r,all⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans zero)
    (out.seed key) h
  obtain ⟨w,i,j,path,hi,hj,done⟩ :=
    carry all out.ra (out.regs _ (by decide)) out.saved (out.index.trans zero)
  refine ⟨_,_,_,LeafAll.join (LeafAll.join (LeafAll.steps (m:=.sign) entry) r) path,
    ?_,?_,done⟩
  · change 4 + 31165283 + i ≤ 31226465
    omega
  · change 4 + 88986548 + j ≤ 89047877
    omega

/-- The seek loop still has the address of the last installed frame. -/
theorem Loaded.last (r : Loaded m h seed ra sp t) : t.getReg .x28 = Frames.addr 823 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  exact parent.last

/-- The first tip's nonce occupies the low half at offset 16 of its record. -/
theorem Loaded.nonce (r : Loaded m h seed ra sp t) :
    extractWord32 (t.getMem 0x4bbb60) 0 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := r.trace
  rw [parent.keep 0x4bbb60 (by decide) (by decide)]
  exact stored.nonce

theorem Loaded.readback (r : Loaded m h seed ra sp t) :
    ∃ v x y z, Source m h v 0 x ∧ Source m h v 1 y ∧ Source m h v 2 z ∧
      let a := h (TopHash.packet (payload x y z))
      (t.getMem 0x4bbb50).toNat + 2^64 * (t.getMem 0x4bbb58).toNat =
        a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120 ∧
      (extractWord32 (t.getMem 0x4bbb68) 0).toNat = 0 ∧
      extractWord32 (t.getMem 0x4bbb68) 1 = 0 := by
  obtain ⟨_,v,u,x,y,z,_,hx,hy,hz,_,stored,parent⟩ := r.trace
  refine ⟨v,x,y,z,hx,hy,hz,?_⟩
  rw [parent.keep 0x4bbb50 (by decide) (by decide),
    parent.keep 0x4bbb58 (by decide) (by decide),
    parent.keep 0x4bbb68 (by decide) (by decide)]
  exact ⟨stored.value,stored.label,stored.twin⟩

#print axioms follow
#print axioms payload_eq
#print axioms Loaded.last
#print axioms Loaded.nonce
#print axioms Loaded.readback
#print axioms keygen
#print axioms signer
end Alias29.U2752.HT3.Launch
