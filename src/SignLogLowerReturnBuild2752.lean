import SignLogLowerReturnLead2752
import SignLogBuilderBanks2752

/-! One physical build for both model calls. Quantifying over the model
after choosing the physical state fixes its triples and query list. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Alias29.U2752.LogHeap.Logical (Inputs Source leaves source)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed judgeIndex treeNumber)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Alias29.U2752.MaskClasses (row2752)
open LowerLeaf (seedWords)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {s d w u : MachineState} {l : Layer} {y : ℕ}

theorem Entry.physicalTree (entry : Entry x d w l y u s) :
    (s.getReg .x11).toNat = treeNumber x.p l := by
  rw [entry.req.treeIndex,entry.req.fields 4320 (by unfold Attached.Route.Fields; decide),
    BitVec.toNat_ushiftRight,packed_pos entry.req.coords,Nat.shiftRight_eq_div_pow]
  have := x.p.1.isLt
  have := x.p.2.1.isLt
  have := x.p.2.2.1.isLt
  cases l <;> simp only [treeNumber,Keys.pos,Attached.Route.shift] <;> omega

def ModelBuild (x : Paid) (s : MachineState) (l : Layer) (y : ℕ) (h : Hash)
    (qs : List Query) (I : Inputs) (p : Place) : Prop :=
  ∃ v z n, SameCall h l s (start x.v p y l) v n ∧ n ≤ 5523 ∧
    CallSide l s v ∧ LogCap.HasCounts v ∧ ModelFields x p v ∧ Builder h l v z qs ∧ Shared l I z ∧
    ∃ i, Prefix image h (stop l) (start x.v p y l) z (n+(4+i)) ∧
      TracePrefix h (stop l) (start x.v p y l) z (n+(4+i)) qs ∧ i ≤ leafSteps l

theorem Entry.commonBuildClassifiedWith {P : Inputs → Prop} (entry : Entry x d w l y u s)
    (launch : Launch x d w) (h : Hash)
    (choose : ∀ t qs, Builder h l s t qs → ∃ I, Source l I t ∧ P I) :
    ∃ t qs I, Builder h l s t qs ∧ Shared l I t ∧ I.tree.toNat = treeNumber x.p l ∧
      TopBank t ∧ incomingBank l t ∧ nextBank l t ∧ heapAllowed x.p l qs ∧ (∀ q ∈ qs, common q) ∧
      ModelBuild x s l y h qs I (baseAt x.p l) ∧ ModelBuild x s l y h qs I (chosenAt x.p l) ∧ P I := by
  obtain ⟨t,r,qs,i,b1,e1,out1,tr1⟩ := buildOne h entry.req.pc entry.req.base entry.req.link
  obtain ⟨top,prev,fresh⟩ := Leaf.requestBanks entry.req e1 out1 entry.top.small entry.current
  obtain ⟨I,src,certificate⟩ := choose t qs b1
  have tree : s.getReg .x11 = I.tree := b1.tree.symm.trans src.1
  have bits : ∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2 := by
    intro f hf k hk
    have small : k < 9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      omega
    rw [← src.2 f hf k small]
    exact flags out1 hf hk
  have pc : r.pc = LowerLeaf.base l := e1.pc.trans (by cases l <;> rfl)
  have sp := (e1.kept .x2 (by decide)).trans entry.req.base
  have permit (a : Addr) :=
    (LowerLeaf.installedQueries a pc pc sp sp rfl rfl tr1 tr1 b1.length b1.length).2
  have generic : ∀ q ∈ qs, common q := by
    intro q mem
    refine ⟨(permit (addr 0 x.p) q mem).1,?_⟩
    cases row : row2752 q with
    | none => rfl
    | some label =>
      have left := (permit (addr 0 x.p) q mem).2 label row
      have right := (permit (addr 1 x.p) q mem).2 label row
      have impossible : Addr.leaf x.p = Addr.branch x.p.2 := left.symm.trans right
      cases impossible
  have model (p : Place) (which : p = baseAt x.p l ∨ p = chosenAt x.p l) :
      heapAllowed x.p l qs ∧ ModelBuild x s l y h qs I p := by
    obtain ⟨v,n,call,lim,side,counts,fields⟩ := entry.isolated launch h which
    obtain ⟨z,g,rs,j,b2,e2,out2,tr2⟩ := buildOne h call.pc call.stack call.link
    have key' : seedWords r = seedWords g := by
      unfold seedWords
      rw [e1.mem 24 (by decide) (by decide),e1.mem 16 (by decide) (by decide),
        e2.mem 24 (by decide) (by decide),e2.mem 16 (by decide) (by decide)]
      exact call.seed
    have tree' := (e1.kept .x11 (by decide)).trans
      (call.tree.trans (e2.kept .x11 (by decide)).symm)
    have p1 : r.pc = LowerLeaf.base l := e1.pc.trans (by cases l <;> rfl)
    have p2 : g.pc = LowerLeaf.base l := e2.pc.trans (by cases l <;> rfl)
    obtain ⟨same,ok⟩ := LowerLeaf.installedQueries (addr (judgeIndex l) x.p) p1 p2
      ((e1.kept _ (by decide)).trans entry.req.base)
      ((e2.kept _ (by decide)).trans call.stack) tree' key' tr1 tr2 b1.length b2.length
    subst rs
    have shared : Shared l I z :=
      ⟨b2.tree.trans (call.tree.symm.trans tree),
        fun f hf k hk => (agreement out1 out2 key' tree' hf hk).symm.trans (src.2 f hf k hk),bits⟩
    obtain ⟨k,path,tr,cap⟩ := b2.path
    exact ⟨ok,v,z,n,call,lim,side,counts,fields,b2,shared,k,call.path.trans path,call.trace.trans tr,cap⟩
  obtain ⟨allowed,left⟩ := model _ (.inl rfl)
  have number : I.tree.toNat = treeNumber x.p l := by rw [← tree]; exact entry.physicalTree
  exact ⟨t,qs,I,b1,⟨src.1,src.2,bits⟩,number,top,prev,fresh,allowed,generic,left,(model _ (.inr rfl)).2,certificate⟩

theorem Builder.physicalSource {h : Hash} {s t : MachineState} {qs : List Query}
    (b : Builder h l s t qs) : Source l ⟨fun f k => t.getMem (source f k),s.getReg .x11⟩ t :=
  ⟨b.tree,fun _ _ _ _ => rfl⟩

theorem Entry.commonBuildClassified (entry : Entry x d w l y u s) (launch : Launch x d w) (h : Hash) :
    ∃ t qs I, Builder h l s t qs ∧ Shared l I t ∧ I.tree.toNat = treeNumber x.p l ∧
      TopBank t ∧ incomingBank l t ∧ nextBank l t ∧ heapAllowed x.p l qs ∧ (∀ q ∈ qs, common q) ∧
      ModelBuild x s l y h qs I (baseAt x.p l) ∧ ModelBuild x s l y h qs I (chosenAt x.p l) := by
  obtain ⟨t,qs,I,build,shared,tree,top,prev,fresh,allowed,generic,left,right,_⟩ :=
    entry.commonBuildClassifiedWith (P := fun _ => True) launch h
      (fun _ _ b => ⟨_,b.physicalSource,trivial⟩)
  exact ⟨t,qs,I,build,shared,tree,top,prev,fresh,allowed,generic,left,right⟩

theorem Entry.commonBuild (entry : Entry x d w l y u s) (launch : Launch x d w) (h : Hash) :
    ∃ t qs I, Builder h l s t qs ∧ Shared l I t ∧ I.tree.toNat = treeNumber x.p l ∧
      TopBank t ∧ incomingBank l t ∧ nextBank l t ∧ heapAllowed x.p l qs ∧
      ModelBuild x s l y h qs I (baseAt x.p l) ∧ ModelBuild x s l y h qs I (chosenAt x.p l) := by
  obtain ⟨t,qs,I,build,shared,tree,top,prev,fresh,allowed,_,left,right⟩ :=
    entry.commonBuildClassified launch h
  exact ⟨t,qs,I,build,shared,tree,top,prev,fresh,allowed,left,right⟩

#print axioms Entry.physicalTree
#print axioms Builder.physicalSource
#print axioms Entry.commonBuildClassifiedWith
#print axioms Entry.commonBuildClassified
#print axioms Entry.commonBuild
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
