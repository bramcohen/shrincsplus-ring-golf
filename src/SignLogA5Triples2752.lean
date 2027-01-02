import SignLogA5Groups2752
import SignLogLeafOpen2752
import SignLogHeapWitness2752

/-! See SignLogA5Triples2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer treePC resultPC)
open Alias29.U2752.LogHeap.Logical (Inputs leaves source)
open LowerLeaf (seedWords)
open Uniform2752.Reuse.Mask (Addr)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u v w : MachineState} {h : Hash} {l : Layer} {f k : ℕ}

structure Builder (h : Hash) (l : Layer) (s t : MachineState) (qs : List Query) : Prop where
  path : ∃ i, Prefix image h (stop l) s t (4+i) ∧
    TracePrefix h (stop l) s t (4+i) qs ∧ i ≤ leafSteps l
  length : qs.length = LowerLeaf.All.blocks l
  cut : ∃ u, LowerFrames.Leaf l (resultPC l) s u ∧ Leaf.Built l h u t
  resumePC : t.pc = LowerFrames.resumePC l
  stack : t.getReg .x2 = 0x18d0
  link : t.getMem 0xb2000 = resultPC l
  tree : t.getMem 0xb2008 = s.getReg .x11

def Shared (l : Layer) (I : Inputs) (t : MachineState) : Prop :=
  t.getMem 0xb2008 = I.tree ∧
  (∀ f, f < leaves l → ∀ k, k < 9 → t.getMem (source f k) = I.triple f k) ∧
  ∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2

private theorem groupIndex (hf : f < leaves l) :
    f/12 < LowerLeaf.groups l ∧ f%12 < LowerLeaf.size l (f/12) := by
  cases l <;> simp only [leaves,LowerFrames.choose,LowerLeaf.groups,LowerLeaf.size,
    LowerLeaf.count] at hf ⊢ <;> omega

private theorem address (hf : f < leaves l) (hk : k < 9) :
    source f k = LeafMark.triples (12*(f/12)+f%12) + BitVec.ofNat 64 (8*k) := by
  have small : leaves l ≤ 992 := by cases l <;> decide
  rw [Nat.div_add_mod]
  apply BitVec.eq_of_toNat_eq
  rw [LowerLeaf.All.triple_addr (hf.trans_le small) hk,source,LowerFrames.w,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem agreement (b : Leaf.Built l h s t) (c : Leaf.Built l h v w)
    (key : seedWords s = seedWords v) (tree : s.getReg .x11 = v.getReg .x11)
    (hf : f < leaves l) (hk : k < 9) : t.getMem (source f k) = w.getMem (source f k) := by
  obtain ⟨hg,hi⟩ := groupIndex hf
  obtain ⟨a1,b1,_,g1,_,_,_,fx1,st1⟩ := b.cuts _ hg
  obtain ⟨a2,b2,_,g2,_,_,_,fx2,st2⟩ := c.cuts _ hg
  obtain ⟨u1,_,_,bat1⟩ := g1.trace
  obtain ⟨u2,_,_,bat2⟩ := g2.trace
  have sd : a1.getMem 24 ++ a1.getMem 16 = a2.getMem 24 ++ a2.getMem 16 := by
    rw [fx1 24 (.inl (by decide)),fx1 16 (.inl (by decide)),
      fx2 24 (.inl (by decide)),fx2 16 (.inl (by decide))]
    exact key
  rw [sd,tree] at bat1
  rw [address hf hk]
  exact (st1.word hi hk).trans ((LowerLeaf.batch_agree bat1 bat2 _ (Nat.zero_le _) hi k hk).trans
    (st2.word hi hk).symm)

theorem flags (b : Leaf.Built l h s t) (hf : f < leaves l)
    (hk : k ∈ [2,5,8]) : (t.getMem (source f k)).toNat < 2 := by
  have k9 : k < 9 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    omega
  obtain ⟨hg,hi⟩ := groupIndex hf
  obtain ⟨_,_,_,g,_,_,_,_,st⟩ := b.cuts _ hg
  obtain ⟨_,_,_,bat⟩ := g.trace
  rw [address hf k9]
  have eq := st.word hi k9
  try dsimp only at eq
  rw [eq]
  exact bat.bits _ (Nat.zero_le _) hi k hk

theorem buildOne (h : Hash) (pc : s.pc = treePC l)
    (sp : s.getReg .x2 = 0x18d0) (link : s.getReg .x1 = resultPC l) :
    ∃ t u qs i, Builder h l s t qs ∧ LowerFrames.Leaf l (resultPC l) s u ∧
      Leaf.Built l h u t ∧ TracePrefix h (stop l) u t i qs := by
  obtain ⟨u,run,entry⟩ := LowerFrames.entry pc
  rw [link] at entry
  have first : Direct.inside PathWindow.entries s.pc := by rw [pc]; cases l <;> decide
  obtain ⟨pre,empty⟩ := PathWindow.ordinary_entry h l first run
  have here : u.pc = LowerLeaf.base l := by rw [entry.pc]; cases l <;> rfl
  have stack := (entry.kept .x2 (by decide)).trans sp
  obtain ⟨t,qs,i,o,steps,trace,_,len,cap,_,_,out⟩ := Leaf.build_prefix h here stack
  refine ⟨t,u,qs,i,⟨⟨i,pre.trans steps,empty.trans trace,cap⟩,len,⟨u,entry,out⟩,?_,
    out.stack.trans stack,(out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans entry.saved,
    (out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans entry.index⟩,entry,out,trace⟩
  rw [out.pc,entry.ret]
  cases l <;> decide

theorem builders (a : Addr) (h : Hash) (pc : s.pc = treePC l) (pc' : v.pc = treePC l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (link : s.getReg .x1 = resultPC l) (link' : v.getReg .x1 = resultPC l)
    (tree : s.getReg .x11 = v.getReg .x11) (key : seedWords s = seedWords v) :
    ∃ t w qs I, Builder h l s t qs ∧ Builder h l v w qs ∧
      (∀ q ∈ qs, permitted a q) ∧ Shared l I t ∧ Shared l I w := by
  obtain ⟨t,u,qs,i,b1,e1,out1,tr1⟩ := buildOne h pc sp link
  obtain ⟨w,y,rs,j,b2,e2,out2,tr2⟩ := buildOne h pc' sp' link'
  have key' : seedWords u = seedWords y := by
    unfold seedWords
    rw [e1.mem 24 (by decide) (by decide),e1.mem 16 (by decide) (by decide),
      e2.mem 24 (by decide) (by decide),e2.mem 16 (by decide) (by decide)]
    exact key
  have tree' := (e1.kept .x11 (by decide)).trans (tree.trans (e2.kept .x11 (by decide)).symm)
  have p1 : u.pc = LowerLeaf.base l := e1.pc.trans (by cases l <;> rfl)
  have p2 : y.pc = LowerLeaf.base l := e2.pc.trans (by cases l <;> rfl)
  obtain ⟨same,ok⟩ := LowerLeaf.installedQueries a p1 p2 ((e1.kept _ (by decide)).trans sp)
    ((e2.kept _ (by decide)).trans sp') tree' key' tr1 tr2 b1.length b2.length
  subst rs
  let I : Inputs := ⟨fun f k => t.getMem (source f k),s.getReg .x11⟩
  have bits : ∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2 :=
    fun _ hf _ hk => flags out1 hf hk
  exact ⟨t,w,qs,I,b1,b2,ok,⟨b1.tree,fun _ _ _ _ => rfl,bits⟩,
    b2.tree.trans tree.symm,fun _ hf _ hk => (agreement out1 out2 key' tree' hf hk).symm,bits⟩

#print axioms buildOne
#print axioms agreement
#print axioms flags
#print axioms builders
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
