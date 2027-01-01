import SignLogA5Leaf2752

/-! See SignLogA5Groups2752.md. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree Alias29.Images.Dp
open Signer.Scan.Attached (Layer)
open TreeLeaf (dst Answer prfClob tailBlock)
open LeafMark (Runs)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Packets (w0 prf_permitted)
open SignerLog.Scan.TargetStages.Issue (TracePrefix)
open SignerLog.Leaf (Invariant relink Inside)
open LeafMark.Fold (total)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t u v w : MachineState} {seed : BitVec 128} {tree : Word}
    {g j n : Nat} {h : Hash}

def seedWords (s : MachineState) := s.getMem 24 ++ s.getMem 16

def groupList (l : Layer) (seed : BitVec 128) (tree : Word) (g : ℕ) : ℕ → ℕ → List Query
  | _, 0 => []
  | j, n+1 => wirePrfHt (layer l) tree.toNat g j seed :: groupList l seed tree g (j+1) n

theorem groupListFacts (a : Uniform2752.Reuse.Mask.Addr) (l : Layer) (seed : BitVec 128) (tree : Word) (g j n : ℕ) :
    (groupList l seed tree g j n).length = n ∧
      ∀ q ∈ groupList l seed tree g j n, permitted a q := by
  induction n generalizing j with
  | zero => exact ⟨rfl,by simp [groupList]⟩
  | succ n ih =>
    obtain ⟨len,ok⟩ := ih (j+1)
    rw [groupList,List.length_cons,len]
    refine ⟨rfl,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · apply prf_permitted a rfl
      unfold w0 wirePrfHt wirePrf
      rw [query_word 1 le_rfl _ (by decide)]
      change (packHdr0 TAG_PRF 0 (layer l) g j 0 0).toNat % 256 = 1
      rw [packHdr0,BitVec.toNat_ofNat]
      unfold TAG_PRF
      omega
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

theorem installedQueries (a : Uniform2752.Reuse.Mask.Addr) (pc : s.pc = base l) (pc' : v.pc = base l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (treeEq : s.getReg .x11 = v.getReg .x11) (seedEq : seedWords s = seedWords v)
    {xs ys : List Query} {i k : ℕ}
    (p : TracePrefix h (stop l) s t i xs) (q : TracePrefix h (stop l) v w k ys)
    (b : xs.length = All.blocks l) (c : ys.length = All.blocks l) :
    xs = ys ∧ ∀ x ∈ xs, permitted a x := by
  obtain ⟨_,_,zs,len,ok,⟨_,_,_,left⟩,_,_,_,right⟩ :=
    builderQueries a h pc pc' sp sp' treeEq seedEq
  rw [(resetLink pc).2] at left
  rw [(resetLink pc').2] at right
  rw [traceLength p left (b.trans len.symm),traceLength q right (c.trans len.symm)]
  exact ⟨rfl,ok⟩

#print axioms groupListFacts
#print axioms collectList
#print axioms groupQueries
#print axioms builderQueries
#print axioms installedQueries
end Alias29.U2752.LowerLeaf
