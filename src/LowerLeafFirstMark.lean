import LowerLeafChain

/-! Handoff from the converted PRF coefficients to the first signer
chain mark. The x6 difference is zero exactly on the selected leaf. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
open Signer.Scan.Attached (Layer)
open LeafPoly (acc coeff evalPoint chainRegs)
open LeafMark (Runs Ports)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1150000

def slot (l : Layer) (d k : Nat) := width l*d+k
def ptr (l : Layer) (flag : Word) (i : Nat) :=
  markAddr l (if flag = 0 then i else 0)

def tailPC : Layer → Word | .ht0 => 0x40d0 | .ht1 => 0x4bfc | .ht2 => 0x56ec

structure AtChain (l : Layer) (s : MachineState) (flag : Word) (n d : Nat) : Prop where
  pc : s.pc = if d < chains l then chainPC l else tailPC l
  ports : Ports s
  top : s.getReg .x8 = coeff n
  ends : s.getReg .x28 = 0x6000
  digit : s.getReg .x9 = BitVec.ofNat 64 d
  delta : s.getReg .x6 = flag
  dest : s.getReg .x24 = ptr l flag (slot l d 0)

structure AtMark (l : Layer) (s : MachineState) (flag : Word) (d k : Nat) : Prop where
  pc : s.pc = markPC l
  ports : Ports s
  ends : s.getReg .x28 = 0x6000
  digit : s.getReg .x9 = BitVec.ofNat 64 d
  step : s.getReg .x29 = BitVec.ofNat 64 k
  stop : s.getReg .x23 = BitVec.ofNat 64 (width l - 1)
  delta : s.getReg .x6 = flag
  dest : s.getReg .x24 = ptr l flag (slot l d k)

variable {l : Layer} {h : Hash} {s t : MachineState} {tree flag : Word} {seed : BitVec 128}
  {n d g i : Nat}

def difference (l : Layer) (s : MachineState) :=
  s.getMem (chosen l) - s.getReg .x4

theorem AtLeaf.start (e : AtLeaf h l s seed tree g i) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps Signer.image s 5 5 t ∧ AtChain l t (difference l s) (digits l g) 0 ∧
      RegsPreserved leafRegs s t ∧ t.mem = s.mem := by
  obtain ⟨t,r,pc,regs,mem,flag,ptr₀,first,ends⟩ := leaf_run e.pc sp
  refine ⟨t,r,⟨pc.trans (if_pos (by cases l <;> decide)).symm,⟨
    (regs _ (by decide)).trans e.ports.mode,(regs _ (by decide)).trans e.ports.input,
    (regs _ (by decide)).trans e.ports.len,(regs _ (by decide)).trans e.ports.output,
    (regs _ (by decide)).trans e.ports.radix⟩,(regs _ (by decide)).trans e.top,
    ends,first,flag,?_⟩,regs,mem⟩
  simpa only [ptr,slot,Nat.mul_zero,Nat.add_zero,ite_self] using ptr₀

theorem AtChain.run (q : AtChain l s flag n d) (hd : d < chains l) (pos : 0 < n) (hn : n ≤ 25) :
    ∃ t, Steps Signer.image s (20+46*n) (23+67*n) t ∧
      AtMark l t flag d 0 ∧ PacketExit l s t ∧
      acc t = LeafPoly.horner (LeafPoly.words s) (evalPoint s) 131 n (0,0,0) := by
  obtain ⟨t,r,e,val⟩ := chain_run (q.pc.trans (if_pos hd)) pos hn q.top q.ports.input
  rw [q.ports.radix] at val
  exact ⟨t,r,⟨e.pc,⟨(e.regs _ (by decide)).trans q.ports.mode,
    (e.regs _ (by decide)).trans q.ports.input,(e.regs _ (by decide)).trans q.ports.len,
    (e.regs _ (by decide)).trans q.ports.output,(e.regs _ (by decide)).trans q.ports.radix⟩,
    (e.regs _ (by decide)).trans q.ends,(e.regs _ (by decide)).trans q.digit,
    e.step,e.last,(e.regs _ (by decide)).trans q.delta,(e.regs _ (by decide)).trans q.dest⟩,
    e,val⟩

def firstSteps (l : Layer) (g : Nat) := 5 + (20 + 46 * digits l g)
def firstCycles (l : Layer) (g : Nat) := 5 + (23 + 67 * digits l g)

theorem first_mark (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t, Runs .sign h s t (7 + prfSteps l 0 + conversionSteps l 0 + firstSteps l 0)
      (7 + prfCycles l 0 + conversionCycles l 0 + firstCycles l 0) (calls l 0) ∧
      AtMark l t (s.getMem (chosen l)) 0 0 ∧ Kept s t ∧
      t.getMem 0x2008 = s.getReg .x11 ∧ t.getReg .x30 = BitVec.ofNat 64 (4096*layer l) ∧
      acc t = LeafPoly.encode (polyAt 1 (coefsOf (digits l 0)
        (joinAns (replies h l (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) 0)))) := by
  obtain ⟨u,r,e,p⟩ := first_leaf h pc
  obtain ⟨v,q,c,regs,mem⟩ := e.start (p.stack.trans sp)
  obtain ⟨t,b,a,out,val⟩ := c.run (by cases l <;> decide)
    (by unfold digits; omega) (by unfold digits size; omega)
  have diff : difference l u = s.getMem (chosen l) := by
    rw [difference,p.frame _ (by unfold OutsideGroup LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; cases l <;> decide),e.leaf]
    exact sub_zero _
  rw [diff] at a
  have total := LeafAll.join r (LeafAll.steps (m := .sign) (q.trans b))
  refine ⟨t,total,a,⟨
    (out.regs _ (by decide)).trans ((regs _ (by decide)).trans p.link),
    (out.regs _ (by decide)).trans ((regs _ (by decide)).trans p.stack),?_⟩,
    (out.frame _ (.inl (by decide))).trans ((congrFun mem _).trans e.index),?_,?_⟩
  · intro z hz
    have hp : LeafPoly.OutsidePacket z := by
      have := hz.1
      unfold LeafPoly.OutsidePacket
      omega
    exact (out.frame z hp).trans ((congrFun mem z).trans (p.frame z hz))
  · rw [out.hdr,word,regs .x4 (by decide),e.leaf,c.digit]
    cases l <;> rfl
  · have same : LeafPoly.words v = LeafPoly.words u := by
      unfold LeafPoly.words MachineState.getMem
      rw [mem]
    have point : evalPoint v = BitVec.ofNat 64 1 := by
      rw [evalPoint,regs .x27 (by decide),e.offset,c.digit]
      rfl
    rw [val,same,point]
    exact LeafPoly.horner_exact _ (by decide) _ _ e.values

end Alias29.U2752.LowerLeaf
