import SignLogA5Marks2752
import Uniform2752JoinLeafDetLeaf

/-! See SignLogA5Leaf2752.md. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Leaf (Invariant relink)
open All
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {h : Hash} {s t u v w : MachineState} {i j c b d g : ℕ}
    {r z tree : Word} {seed : BitVec 128} {xs ys : List Query}

private theorem sameList {α : Type} {x y p q : List α} (e : x ++ p = y ++ q)
    (len : x.length = y.length) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact congrArg₂ List.cons e.1 (ih e.2 (Nat.succ.inj len))

theorem traceLength (p : TracePrefix h (stop l) s t i xs)
    (q : TracePrefix h (stop l) s u j ys) (len : xs.length = ys.length) : xs = ys := by
  have e := p j
  rw [Nat.add_comm j i,q i] at e
  exact sameList e.symm len

def Logged (l : Layer) (h : Hash) (r : Word) (s t : MachineState) (xs : List Query) : Prop :=
  Invariant l t ∧ ∃ i, Prefix SignerLog.image h (stop l) (relink r s) (relink r t) i ∧
    TracePrefix h (stop l) (relink r s) (relink r t) i xs

def Twin (l : Layer) (h : Hash) (a : Uniform2752.Reuse.Mask.Addr) (r z : Word)
    (s t v w : MachineState) (b : ℕ) : Prop :=
  ∃ xs : List Query, xs.length = b ∧ (∀ q ∈ xs, permitted a q) ∧
    Logged l h r s t xs ∧ Logged l h z v w xs

theorem Logged.complete (pre : Logged l h r s u xs) (inv : Invariant l s)
    (run : Exact h s t i c b) (len : xs.length = b) : Logged l h r s t xs := by
  obtain ⟨_,k,_,before⟩ := pre
  obtain ⟨last,path,zs,_,_,tr,size,_⟩ := inv.both r run
  rw [traceLength before tr (len.trans size.symm)]
  exact ⟨last,i,path,tr⟩

theorem Logged.steps (r : Word) (inv : Invariant l s) (h : Hash)
    (st : Steps Signer.image s i c t) : Logged l h r s t [] :=
  ⟨(inv.steps r st).1,i,inv.ordinary_prefix r h st⟩

theorem Logged.trans (p : Logged l h r s t xs) (q : Logged l h r t u ys) :
    Logged l h r s u (xs ++ ys) := by
  obtain ⟨_,i,a,b⟩ := p
  obtain ⟨inv,j,c,d⟩ := q
  exact ⟨inv,i+j,a.trans c,b.trans d⟩

theorem Twin.ends {a : Uniform2752.Reuse.Mask.Addr} (p : Twin l h a r z s t v w b) : Invariant l t ∧ Invariant l w := by
  obtain ⟨_,_,_,left,right⟩ := p
  exact ⟨left.1,right.1⟩

theorem Twin.trans {a : Uniform2752.Reuse.Mask.Addr} {m : MachineState}
    (p : Twin l h a r z s t v w b) (q : Twin l h a r z t u w m c) :
    Twin l h a r z s u v m (b+c) := by
  obtain ⟨x,lx,px,f,g⟩ := p
  obtain ⟨y,ly,py,i,j⟩ := q
  exact ⟨x ++ y,by rw [List.length_append,lx,ly],
    fun k hk => (List.mem_append.mp hk).elim (px k) (py k),f.trans i,g.trans j⟩

theorem chainQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word) {f1 f2 : Word} {n : Nat}
    {s1 s2 t1 t2 : MachineState} (a1 : AtChain l s1 f1 n d) (a2 : AtChain l s2 f2 n d)
    (c1 : Chain l h f1 n d s1 t1) (c2 : Chain l h f2 n d s2 t2)
    (hd : d < chains l) (A : CAgree n d s1 s2) (left : Invariant l s1) (right : Invariant l s2) :
    Twin l h a r z s1 t1 s2 t2 (rounds l) := by
  have mc := max_chains l
  have buf := buf_range l
  obtain ⟨u1,st1,m1,p1,acc1,b1⟩ := c1.setup
  obtain ⟨u2,st2,m2,p2,acc2,b2⟩ := c2.setup
  have hacc : LeafPoly.acc u1 = LeafPoly.acc u2 := by
    rw [acc1,acc2,horner_congr _ _ n A.words]
    unfold LeafPoly.evalPoint
    rw [A.r27,a1.digit,a2.digit]
  have M : MAgree d u1 u2 := by
    refine ⟨congrArg Prod.fst hacc,congrArg (fun x => x.2.1) hacc,congrArg (fun x => x.2.2) hacc,
      ?_,?_,?_,?_⟩
    · rw [p1.hdr,p2.hdr]
      unfold word
      rw [A.r4,a1.digit,a2.digit]
    · rw [p1.frame _ (Or.inl (by decide)),p2.frame _ (Or.inl (by decide))]
      exact A.idx
    · intro a ha
      rw [p1.pad a ha,p2.pad a ha]
    · intro e he c hc
      obtain ⟨en,cs⟩ := ep_small (show e < 22 by omega) hc
      rw [p1.frame _ (Or.inr (by omega)),p2.frame _ (Or.inr (by omega))]
      exact A.ends e he c hc
  obtain ⟨v1,w1,via1,-,sv1,rg1,out1⟩ := b1.path
  obtain ⟨v2,w2,via2,-,sv2,rg2,out2⟩ := b2.path
  obtain ⟨_,xs,len,⟨p,ok⟩,q,_⟩ := marksQueries a hd (rounds l) (Nat.zero_add _) via1 via2 M p1.low
  have x := Logged.steps r left h st1
  have y := Logged.steps z right h st2
  obtain ⟨iv,pv,tv⟩ := p.linked x.1 r
  obtain ⟨iw,pw,tw⟩ := q.linked y.1 z
  have lx : Logged l h r s1 v1 xs := x.trans (ys := xs) ⟨iv,_,pv,tv⟩
  have ly : Logged l h z s2 v2 xs := y.trans (ys := xs) ⟨iw,_,pw,tw⟩
  exact ⟨xs,len,ok,lx.complete left c1.run len,ly.complete right c2.run len⟩

theorem viaQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word) {f1 f2 : Word} {n : Nat}
    (p1 : Via l h f1 n d s t) (hn : n ≤ 25) (p2 : Via l h f2 n d v w)
    (a1 : AtChain l s f1 n d) (a2 : AtChain l v f2 n d) (A : CAgree n d s v)
    (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (rounds l * (chains l - d)) := by
  induction p1 generalizing v w with
  | endAt s =>
    rw [p2.stop' rfl,Nat.sub_self,Nat.mul_zero]
    exact ⟨[],rfl,by simp,Logged.steps r left h (.refl _),Logged.steps z right h (.refl _)⟩
  | @next d s u t hd c1 rest1 ih =>
    obtain ⟨u2,c2,rest2⟩ := p2.head hd
    have pre := chainQueries a r z a1 a2 c1 c2 hd A left right
    have tail := ih rest2 c1.next c2.next (chain_agree a1 a2 c1 c2 hd hn A) pre.ends.1 pre.ends.2
    rw [show chains l - d = (chains l - (d+1))+1 by omega,Nat.mul_succ,Nat.add_comm]
    exact pre.trans tail

theorem resultQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word)
    (q1 : ResultLeaf l h s t seed tree g j) (q2 : ResultLeaf l h v w seed tree g j)
    (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (loopCalls l) := by
  let s1 := s
  let s2 := v
  obtain ⟨u1,v1,st1,mem1,ac1,via1,disp1⟩ := q1.trace
  obtain ⟨u2,v2,st2,mem2,ac2,via2,disp2⟩ := q2.trace
  have e1 := q1.enter
  have e2 := q2.enter
  have rg1 := leaf_entry e1.pc st1
  have rg2 := leaf_entry e2.pc st2
  have hn : digits l g ≤ 25 := by
    have : size l g ≤ 12 := by unfold size; omega
    unfold digits; omega
  have wd (s u : MachineState) (m : u.mem = s.mem) : LeafPoly.words u = LeafPoly.words s := by
    unfold LeafPoly.words MachineState.getMem
    rw [m]
  have A : CAgree (digits l g) 0 u1 u2 := by
    refine ⟨?_,?_,?_,?_,fun e he => absurd he (Nat.not_lt_zero _)⟩
    · intro k hk
      rw [wd s1 u1 mem1,wd s2 u2 mem2,e1.values k hk,e2.values k hk]
    · rw [rg1 _ (by decide),rg2 _ (by decide),e1.leaf,e2.leaf]
    · rw [rg1 _ (by decide),rg2 _ (by decide),e1.offset,e2.offset]
    · have m1 : u1.getMem 0x2008 = s1.getMem 0x2008 := by unfold MachineState.getMem; rw [mem1]
      have m2 : u2.getMem 0x2008 = s2.getMem 0x2008 := by unfold MachineState.getMem; rw [mem2]
      rw [m1,m2,e1.index,e2.index]
  have x := Logged.steps r left h st1
  have y := Logged.steps z right h st2
  obtain ⟨xs,len,ok,f,g'⟩ := viaQueries a r z via1 hn via2 ac1 ac2 A x.1 y.1
  have size : xs.length = loopCalls l := len
  exact ⟨xs,size,ok,(x.trans f).complete left q1.run size,(y.trans g').complete right q2.run size⟩

theorem batchQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word)
    (q1 : Batch l h seed tree g j s t) (q2 : Batch l h seed tree g j v w)
    (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (loopCalls l * (size l g - j)) := by
  induction q1 generalizing v w with
  | @last i s1 t1 endAt r1 =>
    rcases q2.split with ⟨_,r2⟩ | ⟨m,_⟩
    · rw [show size l g - i = 1 by omega,Nat.mul_one]
      exact resultQueries a r z r1 r2 left right
    · omega
  | @next i s1 u1 t1 more r1 rest1 ih =>
    rcases q2.split with ⟨e,_⟩ | ⟨_,u2,r2,rest2⟩
    · omega
    have pre := resultQueries a r z r1 r2 left right
    have tail := ih rest2 pre.ends.1 pre.ends.2
    rw [show size l g - i = (size l g - (i+1))+1 by omega,Nat.mul_succ,Nat.add_comm]
    exact pre.trans tail

#print axioms traceLength
#print axioms Logged.complete
#print axioms Logged.steps
#print axioms Logged.trans
#print axioms Twin.ends
#print axioms Twin.trans
#print axioms chainQueries
#print axioms viaQueries
#print axioms resultQueries
#print axioms batchQueries
end Alias29.U2752.LowerLeaf
