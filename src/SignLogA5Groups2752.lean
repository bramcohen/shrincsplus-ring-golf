import Uniform2752JoinLeafDetChain
import SignLogLeafPrefix2752
import SignLogPacketClass2752
import Uniform2752JoinLeafDetLeaf

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

section
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word)
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Packets (w0 chain_permitted)
open SignerLog.Leaf (Invariant relink)
open LeafMark.Fold (total)
variable {l : Layer} {s t : MachineState} {i d : ℕ} {h : Hash} {qs : List Query}

theorem AskedRun.linked (run : AskedRun h s t i qs) (inv : Invariant l s) (r : Word) :
    Invariant l t ∧ Prefix SignerLog.image h (stop l) (relink r s) (relink r t) i ∧
      TracePrefix h (stop l) (relink r s) (relink r t) i qs := by
  induction run with
  | steps st => exact ⟨(inv.steps r st).1,inv.ordinary_prefix r h st⟩
  | @hash s op mode valid =>
    have go := (inv.fetched op).2.1.no_stop r
    obtain ⟨next,ask,eq⟩ := inv.hash r (h (hashInput s)) op mode valid
    have x := Prefix.hash (h := h) go ask.op ask.mode ask.valid
    have y := TracePrefix.hash (h := h) go ask.op ask.mode ask.valid
    rw [ask.input] at x y
    rw [← eq]
    exact ⟨next,x,y⟩
  | trans _ _ first last =>
    obtain ⟨mid,f,x⟩ := first inv
    obtain ⟨next,g,y⟩ := last mid
    exact ⟨next,f.trans g,x.trans y⟩

private theorem high (x y : Word) (n : ℕ) (big : 12 ≤ n) :
    (x ||| (y <<< n)).toNat % 4096 = x.toNat % 4096 := by
  have eq : (x ||| (y <<< n)).setWidth 12 = x.setWidth 12 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,small,
      show ¬ n ≤ i by omega,show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

theorem PacketExit.low (p : PacketExit l s t) : (t.getReg .x30).toNat % 4096 = 0 := by
  rw [p.hdr,word,high _ _ 28 (by decide),BitVec.or_comm,high _ _ 16 (by decide)]
  cases l <;> rfl

def builderAllowed (a : Uniform2752.Reuse.Mask.Addr) (q : Query) :=
  permitted a q ∧ (w0 q % 4096 = 0 ∨ w0 q % 256 = 1)

theorem markAllowed (a : Uniform2752.Reuse.Mask.Addr) (low : (s.getReg .x30).toNat % 4096 = 0) :
    builderAllowed a (mkQuery 1 le_rfl (LeafMark.packet s)) := by
  have eq : w0 (mkQuery 1 le_rfl (LeafMark.packet s)) % 4096 = 0 := by
    rw [w0,query_word 1 le_rfl _ (by decide)]
    simp only [LeafMark.packet,if_true]
    rw [BitVec.or_comm,← BitVec.or_assoc,high _ _ 33 (by decide),
      high _ _ 40 (by decide)]
    exact low
  exact ⟨chain_permitted a rfl (by omega) (by omega),.inl eq⟩

def AllowedRun (a : Uniform2752.Reuse.Mask.Addr) (h : Hash) (s t : MachineState) (i : ℕ) (qs : List Query) :=
  AskedRun h s t i qs ∧ ∀ q ∈ qs, builderAllowed a q

theorem marksQueries (a : Uniform2752.Reuse.Mask.Addr) {f1 f2 : Word} {k : Nat} {s1 s2 u1 u2 : MachineState}
    (hd : d < chains l) (n : ℕ) (cap : k+n = rounds l)
    (q1 : ViaMarks l h f1 d k s1 u1) (q2 : ViaMarks l h f2 d k s2 u2)
    (A : MAgree d s1 s2) (low : (s1.getReg .x30).toNat % 4096 = 0) :
    MAgree d u1 u2 ∧ ∃ xs : List Query, xs.length = n ∧
      AllowedRun a h s1 u1 (total (roundSteps l f1 d) k n) xs ∧
      AllowedRun a h s2 u2 (total (roundSteps l f2 d) k n) xs := by
  induction n generalizing k s1 s2 with
  | zero =>
    rw [q1.stop' cap,q2.stop' cap]
    exact ⟨A,[],rfl,⟨.steps (.refl _),by simp⟩,⟨.steps (.refl _),by simp⟩⟩
  | succ n ih =>
    have hk : k < rounds l := by omega
    obtain ⟨e1,t1,r1,rest1⟩ := q1.head hk
    obtain ⟨e2,t2,r2,rest2⟩ := q2.head hk
    obtain ⟨next,hdr,w,code,left,right⟩ := turn_queries e1 e2 hd hk r1 r2 A
    obtain ⟨last,xs,len,⟨lrun,ok⟩,rrun,_⟩ :=
      ih (k := k+1) (by omega) rest1 rest2 next (by rw [hdr]; exact low)
    have safe := markAllowed (s := w) a (by rw [code]; exact low)
    have all : ∀ q ∈ [mkQuery 1 le_rfl (LeafMark.packet w)] ++ xs, builderAllowed a q := by
      intro q mem
      rcases List.mem_append.mp mem with m|m
      · rw [List.mem_singleton.mp m]
        exact safe
      · exact ok q m
    exact ⟨last,[mkQuery 1 le_rfl (LeafMark.packet w)] ++ xs,by simp [len],⟨left.trans lrun,all⟩,right.trans rrun,all⟩
end

section
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Leaf (Invariant relink)
open All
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
  ∃ xs : List Query, xs.length = b ∧ (∀ q ∈ xs, builderAllowed a q) ∧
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
end

section
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree Alias29.Images.Dp
open Signer.Scan.Attached (Layer)
open TreeLeaf (dst)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Packets (w0 prf_permitted)
open SignerLog.Scan.TargetStages.Issue (TracePrefix)
open SignerLog.Leaf (Invariant relink Inside)
open LeafMark.Fold (total)
variable {l : Layer} {s t u v w : MachineState} {seed : BitVec 128} {tree : Word}
    {g j n : Nat} {h : Hash}

def seedWords (s : MachineState) := s.getMem 24 ++ s.getMem 16

def groupList (l : Layer) (seed : BitVec 128) (tree : Word) (g : ℕ) : ℕ → ℕ → List Query
  | _, 0 => []
  | j, n+1 => wirePrfHt (layer l) tree.toNat g j seed :: groupList l seed tree g (j+1) n

theorem groupListFacts (a : Uniform2752.Reuse.Mask.Addr) (l : Layer) (seed : BitVec 128) (tree : Word) (g j n : ℕ) :
    (groupList l seed tree g j n).length = n ∧
      ∀ q ∈ groupList l seed tree g j n, builderAllowed a q := by
  induction n generalizing j with
  | zero => exact ⟨rfl,by simp [groupList]⟩
  | succ n ih =>
    obtain ⟨len,ok⟩ := ih (j+1)
    rw [groupList,List.length_cons,len]
    refine ⟨rfl,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · have header : w0 (wirePrfHt (layer l) tree.toNat g j seed) % 256 = 1 := by
        unfold w0 wirePrfHt wirePrf
        rw [query_word 1 le_rfl _ (by decide)]
        change (packHdr0 TAG_PRF 0 (layer l) g j 0 0).toNat % 256 = 1
        rw [packHdr0,BitVec.toNat_ofNat]
        unfold TAG_PRF
        omega
      exact ⟨prf_permitted a rfl header,.inr header⟩
    · exact ok q m

private def storeHeader (l : Layer) (s : MachineState) (g j : Nat) :=
  (s.setMem 0x2000 (header l g j)).setPC (prf l + 4)

private theorem issueList (r : Word) (inv : Invariant l s) (h : Hash) (c : Calling l s seed tree g j n) (hj : j < 13) :
    ∃ t, Logged l h r s t [wirePrfHt (layer l) tree.toNat g j seed] := by
  have hc := remaining_at l
  have sd : fetch Signer.image s = some (.base (.SD .x10 .x20 0)) :=
    (CodeAt.fetch_at hc 0 _ rfl s (by simpa using c.pc)).trans rfl
  have op : ordinaryStep s (.base (.SD .x10 .x20 0)) = some (storeHeader l s g j) := by
    rw [classify_sound (m := .store .d .x10 .x20 0#64) rfl, Micro.exec, c.src, c.tag,
      StoreKind.width, if_pos (by decide), StoreKind.write, c.pc]
    rfl
  let u := storeHeader l s g j
  have valid : hashArgumentsValid u = true := by
    apply hashArgumentsValid_of u 0x2000 (dst j) 1 c.src c.bytes c.out le_rfl (by decide) (by decide)
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      omega
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      unfold MEMORY_BYTES
      omega
  have input : hashInput u = wirePrfHt (layer l) tree.toNat g j seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u 0x2000 1 le_rfl _ c.src c.bytes (by decide) (by decide)
    intro i hi
    have q := c.packet
    interval_cases i
    · rfl
    · exact q.index.trans (by simp)
    · exact q.lo
    · exact q.hi
    · exact q.pad₀
    · exact q.pad₁
    · exact q.pad₂
    · exact q.pad₃
  have ecall : fetch Signer.image u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 1 _ rfl u rfl).trans decode_ecall
  have steps : Steps Signer.image s 1 1 u := .step sd op (.refl _)
  have run := (AskedRun.steps (h := h) steps).trans (.hash ecall c.zero valid)
  rw [List.nil_append,input] at run
  obtain ⟨last,path,trace⟩ := run.linked inv r
  exact ⟨_,last,_,path,trace⟩

theorem collectList (r : Word) (h : Hash) (c : Before l s seed tree g j n)
    (hj : j+n ≤ 13) (inv : Invariant l s) :
    ∃ t, Logged l h r s t (groupList l seed tree g j n) := by
  induction n generalizing j s with
  | zero => exact ⟨s,Logged.steps r inv h (.refl _)⟩
  | succ n ih =>
    rw [Before,if_neg (by omega)] at c
    obtain ⟨u,run,head,_⟩ := turn_exact h c (by omega)
    obtain ⟨_,issue⟩ := issueList r inv h c (by omega)
    have first := issue.complete inv run rfl
    obtain ⟨t,tail⟩ := ih head (by omega) first.1
    exact ⟨t,first.trans tail⟩

private theorem groupFront (r : Word) (h : Hash) (ready : Ready l s g tree)
    (hg : g < groups l) (inv : Invariant l s) :
    ∃ t, Logged l h r s t (groupList l (seedWords s) tree g 0 (calls l g)) := by
  obtain ⟨u,setup,prepared⟩ := setup_run ready hg
    (show TreeLeaf.Seed s (seedWords s) from TreeLeaf.Seed.of_words rfl)
  have lead := Logged.steps r inv h setup
  have before : Before l u (seedWords s) tree g 0 (calls l g) := prepared.call
  obtain ⟨t,tail⟩ := collectList r h before (by unfold calls size; omega) lead.1
  exact ⟨t,lead.trans tail⟩

theorem groupQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word) (hg : g < groups l)
    (rs : Ready l s g tree) (rv : Ready l v g tree)
    (p : Group l h s t g tree) (q : Group l h v w g tree)
    (seedEq : seedWords s = seedWords v) (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (groupBlocks l g) := by
  obtain ⟨u,run,_,b⟩ := p.trace
  obtain ⟨y,run',_,b'⟩ := q.trace
  obtain ⟨_,f⟩ := groupFront r h rs hg left
  obtain ⟨_,f'⟩ := groupFront z h rv hg right
  change Batch l h (seedWords s) tree g 0 u t at b
  change Batch l h (seedWords v) tree g 0 y w at b'
  rw [← seedEq] at b' f'
  obtain ⟨len,ok⟩ := groupListFacts a l (seedWords s) tree g 0 (calls l g)
  have pre : Twin l h a r z s u v y (calls l g) :=
    ⟨_,len,ok,f.complete left run len,f'.complete right run' len⟩
  exact pre.trans (batchQueries a r z b b' pre.ends.1 pre.ends.2)

private theorem stableSeed (f : All.Fixed s t) : seedWords t = seedWords s := by
  rw [seedWords,seedWords,f 24 (.inl (by decide)),f 16 (.inl (by decide))]

private theorem suffixQueries (a : Uniform2752.Reuse.Mask.Addr) (r z : Word) (h : Hash) (n : ℕ)
    (cap : g+n = groups l)
    (rs : g < groups l → Ready l s g tree) (rv : g < groups l → Ready l v g tree)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (seedEq : seedWords s = seedWords v) (left : Invariant l s) (right : Invariant l v) :
    ∃ t w, Twin l h a r z s t v w (total (groupBlocks l) g n) := by
  induction n generalizing g s v with
  | zero =>
    exact ⟨s,v,[],rfl,by simp,Logged.steps r left h (.refl _),Logged.steps z right h (.refl _)⟩
  | succ n ih =>
    have hg : g < groups l := by omega
    obtain ⟨u,_,_,_,_,p⟩ := group_run_all h (rs hg) hg sp
    obtain ⟨y,_,_,_,_,q⟩ := group_run_all h (rv hg) hg sp'
    have pre := groupQueries a r z hg (rs hg) (rv hg) p q seedEq left right
    have same : seedWords u = seedWords y := by
      rw [stableSeed (All.Prior.group p.toGroupFrame hg).fixed,
        stableSeed (All.Prior.group q.toGroupFrame hg).fixed,seedEq]
    obtain ⟨t,w,tail⟩ := ih (g := g+1) (by omega) p.next q.next
      (p.stack.trans sp) (q.stack.trans sp') same pre.ends.1 pre.ends.2
    exact ⟨t,w,pre.trans tail⟩

private theorem resetLink (pc : s.pc = base l) :
    Invariant l (s.setReg .x1 0) ∧ relink (s.getReg .x1) (s.setReg .x1 0) = s := by
  have here : Inside l (s.setReg .x1 0) :=
    .inl (by change SignerLog.Leaf.body l s.pc = true; rw [pc]; cases l <;> decide)
  refine ⟨⟨rfl,.inr here⟩,?_⟩
  rw [here.active]
  apply MachineState.ext' <;> try rfl
  funext x
  cases x <;> rfl

private theorem lead (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) (h : Hash) :
    ∃ t, Logged l h (s.getReg .x1) (s.setReg .x1 0) t [] ∧ Ready l t 0 (s.getReg .x11) ∧
      t.getReg .x2 = 0x18d0 ∧ seedWords t = seedWords s := by
  obtain ⟨t,run,ready,regs,mem⟩ := start (s := s.setReg .x1 0) (l := l) pc
  refine ⟨t,Logged.steps _ (resetLink pc).1 h run,ready,(regs _ (by decide)).trans sp,?_⟩
  rw [seedWords,mem 24 (by decide),mem 16 (by decide)]
  rfl

theorem builderQueries (a : Uniform2752.Reuse.Mask.Addr) (h : Hash) (pc : s.pc = base l) (pc' : v.pc = base l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (treeEq : s.getReg .x11 = v.getReg .x11) (seedEq : seedWords s = seedWords v) :
    ∃ t w, Twin l h a (s.getReg .x1) (v.getReg .x1)
      (s.setReg .x1 0) t (v.setReg .x1 0) w (All.blocks l) := by
  obtain ⟨u,left,p,x,e⟩ := lead pc sp h
  obtain ⟨y,right,q,z,f⟩ := lead pc' sp' h
  rw [treeEq] at p
  obtain ⟨t,w,xs,len,ok,b,c⟩ := suffixQueries a (s.getReg .x1) (v.getReg .x1) h
    (groups l) (Nat.zero_add _) (fun _ => p) (fun _ => q) x z
    (e.trans (seedEq.trans f.symm)) left.1 right.1
  exact ⟨t,w,xs,len,ok,left.trans b,right.trans c⟩

theorem installedHeaders (a : Uniform2752.Reuse.Mask.Addr) (pc : s.pc = base l) (pc' : v.pc = base l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (treeEq : s.getReg .x11 = v.getReg .x11) (seedEq : seedWords s = seedWords v)
    {xs ys : List Query} {i k : ℕ}
    (p : TracePrefix h (stop l) s t i xs) (q : TracePrefix h (stop l) v w k ys)
    (b : xs.length = All.blocks l) (c : ys.length = All.blocks l) :
    xs = ys ∧ ∀ x ∈ xs, builderAllowed a x := by
  obtain ⟨_,_,zs,len,ok,⟨_,_,_,left⟩,_,_,_,right⟩ :=
    builderQueries a h pc pc' sp sp' treeEq seedEq
  rw [(resetLink pc).2] at left
  rw [(resetLink pc').2] at right
  rw [traceLength p left (b.trans len.symm),traceLength q right (c.trans len.symm)]
  exact ⟨rfl,ok⟩

theorem installedQueries (a : Uniform2752.Reuse.Mask.Addr) (pc : s.pc = base l) (pc' : v.pc = base l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (treeEq : s.getReg .x11 = v.getReg .x11) (seedEq : seedWords s = seedWords v)
    {xs ys : List Query} {i k : ℕ}
    (p : TracePrefix h (stop l) s t i xs) (q : TracePrefix h (stop l) v w k ys)
    (b : xs.length = All.blocks l) (c : ys.length = All.blocks l) :
    xs = ys ∧ ∀ x ∈ xs, permitted a x := by
  obtain ⟨eq,ok⟩ := installedHeaders a pc pc' sp sp' treeEq seedEq p q b c
  exact ⟨eq,fun x hx => (ok x hx).1⟩
end

#print axioms markAllowed
#print axioms marksQueries
#print axioms Twin.ends
#print axioms Twin.trans
#print axioms chainQueries
#print axioms viaQueries
#print axioms resultQueries
#print axioms batchQueries
#print axioms groupListFacts
#print axioms groupQueries
#print axioms suffixQueries
#print axioms builderQueries
#print axioms installedHeaders
#print axioms installedQueries
end Alias29.U2752.LowerLeaf
