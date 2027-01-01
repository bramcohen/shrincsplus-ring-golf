import SignLogA5Packets2752

/-! Preserve the root discriminator with the actual step witnesses.
Root rules specialize SignLogHeapSearchDet2752 at 2a90ec48e.
See SignLogA5Tagged2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span Kept loc word_eq_getWord32 stateAddr incWord current)
open LogHeads.Append (Chain pointer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {n j : ℕ} {xs : List Word} {d : Word}
variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {li ri : ℕ}
open Uniform2752.Digest (Place)
def taggedEnd (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : Prop :=
  (H.active ≠ 1 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l) ∨
  RootHit l I H t

def taggedReal (l : Layer) (I : Inputs) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState) : Prop :=
  Real l I (RootHit l I) Inv c s ∧
  (c.phase = .stopped → taggedEnd l I c.H s)

private def TaggedDet (l : Layer) (I : Inputs) (h : Hash)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  lex3 (rank l) (succ l I h c) c ∧
    ∃ t k, taggedReal l I Inv (succ l I h c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      k + c.L.steps ≤ (succ l I h c).L.steps

private theorem taggedOf {c : Config}
    (w : ∃ c' t k qs, c' = succ l I h c ∧ qs = queries l I h c ∧ lex3 (rank l) c' c ∧
      taggedReal l I Inv c' t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      k + c.L.steps ≤ c'.L.steps) : TaggedDet l I h Inv c s := by
  obtain ⟨c',t,k,qs,e,q,lt,r,p,tr,b⟩ := w
  subst e; subst q
  exact ⟨lt,t,k,r,p,tr,b⟩

private theorem taggedRow
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (re : Real l I (RootHit l I) Inv ⟨H,.row,L⟩ s) (one : H.active = 1) :
    TaggedDet l I h Inv ⟨H,.row,L⟩ s := by
  obtain ⟨⟨here,pc,hc,rr⟩,inv,sh⟩ := re
  change Shape l H none at sh
  have t1 : H.top = H.frame 1 := by unfold Heap.top; rw [one]
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have cz : (H.frame 1).cur ≠ 0 := t1 ▸ row_cur hc
  have mk : H.made none 1 := (made_none H 1).2 cz
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) :=
    here.real.room _ (by omega) (by have := count_four l; omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have sup1 : H.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [t1,one]
  have oth1 : H.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [t1,one]
  have a : RootAt l I H s :=
    ⟨here,pc,one,rr.drawn,rr.partner,rr.step,rr.side,by rw [sup1,t1]; exact dr,by rw [t1]; exact bd⟩
  have tag := sh.root.1 mk
  obtain ⟨U,x,V,split,ce⟩ := sh.root.2 cz
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl : H.pa 1 < count l := by have := count_four l; omega
  have roomP := here.real.room _ (by omega) pl
  obtain ⟨d,ch⟩ := here.real.chains _ p23 _ tag
  rw [split] at ch
  have ch' := Chain.drop ch
  have xm : x ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split]; simp
  obtain ⟨xz,_⟩ := tagged_link pl roomP xm
  have slot : rootSlot s = x + 28 := by
    have sv : rootSaved s = x + 28 := by rw [a.saved,t1,ce,xz]
    have nz : rootSaved s ≠ 0 := by
      rw [a.saved,t1]
      intro e
      apply cz
      have := congrArg BitVec.toNat e
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at this
      have lt := (H.frame 1).cur.isLt
      have z64 : BitVec.toNat (0 : Word) = 0 := rfl
      have z : BitVec.toNat (0 : BitVec 32) = 0 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [z]; omega
    unfold rootSlot; rw [if_neg nz,sv]
  rw [← slot] at ch'
  obtain ⟨t,k,pl0,hk,out⟩ := a.run ch'
  obtain ⟨pre,trace⟩ := pl0.quiet.sound h
  have entry : RowEntry H none 1 := .inl ⟨rfl,one.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.restate st cu) 1 := by
    have e := restate_next H st cu; rw [one] at e; exact e
  rcases out with ⟨xn,at1⟩ | ⟨y,W,xe,real,tpc,x4,x17,x18⟩
  · have sh' : Shape l H.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [restate_one one]; show H.top.step + 1 = _; rw [t1])
        (by unfold Heap.advanced; rw [restate_one one])
    refine taggedOf ⟨⟨H.advanced,.seek,L.add (rowBook 0)⟩,t,k,[],
      (by rw [succ_row,if_neg (by omega)]; unfold rootNext
          rw [rootRest_row pl roomP cz split ce,xn]; rfl),rfl,?_,⟨⟨at1,advInv H L inv,sh'⟩,by intro e; cases e⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H) (by omega) (by rw [one]; exact hc2)
        (by rw [one,t1]; exact bd)
      exact lex3_fst (show remaining l H.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · subst xe
    have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = (U ++ [x]) ++ y :: W := by
      rw [split]; simp
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split']; simp
    obtain ⟨_,ynz⟩ := tagged_link pl roomP ym
    have sh' : Shape l (H.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [restate_one one]; show H.top.step = _; rw [t1]) split'
        (by unfold Heap.cursored; rw [restate_one one]) ynz
    refine taggedOf ⟨⟨H.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,k,[],
      (by rw [succ_row,if_neg (by omega)]; unfold rootNext
          rw [rootRest_row pl roomP cz split ce]; rfl),rfl,?_,
      ⟨⟨.inr (a.hit ym real tpc x4 x17 x18 sh'),hitInv H L _ inv,trivial⟩,fun _ => .inr (a.hit ym real tpc x4 x17 x18 sh')⟩,pre,trace,?_⟩
    · exact lex3_snd (remaining_cursored (l := l) H _) (by simp [rank,weight])
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

private theorem taggedResume
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (re : Real l I (RootHit l I) Inv ⟨H,.resume n,L⟩ s) (low : H.active < 4) :
    TaggedDet l I h Inv ⟨H,.resume n,L⟩ s := by
  obtain ⟨at0,inv,sh⟩ := re
  change AtResume l I H s n at at0
  change Shape l H (some n) at sh
  obtain ⟨two,dA,c0,_,_⟩ := sh.resume_facts
  have hA := at0.active
  have half : H.active / 2 = 1 := by omega
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have c4 := count_four l
  -- the pop to the root
  have pa := parent_addr at0.real at0.frame (by omega) hA.2
  have bb : (H.frame (H.active / 2)).step % 2 < 2 := Nat.mod_lt _ (by decide)
  have dA' : H.active = 2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2 := dA.symm
  have sib : s.getReg .x4 ^^^ 64 = addr (H.pa (H.active / 2)) := by
    have e : addr H.active = addr (2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2) :=
      congrArg addr dA'
    rw [at0.frame,e]
    exact sibling_addr (l := l) bb (by omega)
  have pl : H.pa (H.active / 2) < count l := by unfold Heap.pa; omega
  obtain ⟨u,run,upc,kp,x4,x9,x8,x13,x14,_⟩ := (LogHeap.Seek.shared l).resume at0.pc
    (by rw [at0.frame]; exact addr_span (l := l) hA.2) (by rw [pa]; exact addr_span (l := l) (by omega))
    (by rw [sib]; exact addr_span (l := l) pl)
  have pln := seek_plain run
  have real := (at0.real.congr kp.mem (keeps_kept kp)).popped
  have mk : H.made (some n) 1 := .inr ⟨rfl,half.symm⟩
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) := at0.real.room _ (by omega) (by omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have pt : H.popped.top = H.frame 1 := by rw [popped_top,half]
  have pact : H.popped.active = 1 := half
  have supE : H.popped.supplier = H.active := by
    unfold Heap.supplier; rw [popped_top]; exact dA'.symm
  have sup1 : H.popped.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [pt,pact]
  have a : RootAt l I H.popped u := by
    refine ⟨⟨real,⟨by rw [pact],by rw [pact]; omega⟩,by rw [x4,pa]; rfl⟩,upc,pact,
      by rw [x9,at0.frame,supE],by rw [x8,sib]; rfl,
      by rw [x13,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [x14,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [sup1,pt]; exact dr,by rw [pt]; exact bd⟩
  -- the fresh entry: the head cell of the root tag's bucket
  have tag : H.rootTag < 128 := sh.root.1 mk
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl1 : H.pa 1 < count l := by omega
  obtain ⟨d,ch⟩ := real.chains _ p23 _ tag
  have c01 : (H.frame 1).cur = 0 := by rw [← half]; exact c0
  have oth1 : H.popped.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [pt,pact]
  have slot : rootSlot u = cell l (H.pa 1) H.rootTag := by
    have sv : rootSaved u = 0 := by rw [a.saved,pt,c01]; rfl
    have ptr : pointer u (u.getReg .x8 + 8) = LogHeap.heads l (H.pa 1) := by
      unfold pointer
      rw [a.partnerReg,oth1,(real.static _ (by omega) pl1).limit]
      refine ze_trunc _ ?_
      have := lists_fit (l := l) pl1
      rw [limit_nat pl1]; omega
    have lab : rootLabel u <<< (2 : Nat) = w (4 * H.rootTag) := by
      rw [a.label]
      have rp : H.popped.rootRec = H.rootRec := rfl
      rw [rp]
      apply BitVec.eq_of_toNat_eq
      unfold Heap.rootTag at tag ⊢
      rw [BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
      omega
    unfold rootSlot
    rw [if_pos sv,ptr,lab]
    rfl
  have ch' : Chain u (rootSlot u) (tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag) d := by
    rw [slot]; exact ch
  obtain ⟨t,k,pl0,hk,out⟩ := a.run ch'
  obtain ⟨pre,trace⟩ := (pln.trans pl0).quiet.sound h
  have entry : RowEntry H (some n) 1 := .inr ⟨rfl,two,half.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.popped.restate st cu) 1 := by
    have e := popped_next H st cu; rw [half] at e; exact e
  have po (st : ℕ) (cu : BitVec 32) : (H.popped.restate st cu).frame 1 = ⟨(H.frame 1).recs,st,cu⟩ := by
    have e := popped_self H st cu; rw [half] at e; exact e
  rcases out with ⟨xn,at1⟩ | ⟨y,W,xe,realT,tpc,x4',x17,x18⟩
  · have sh' : Shape l H.popped.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [po]; show H.popped.top.step + 1 = _; rw [pt])
        (by unfold Heap.advanced; rw [po])
    refine taggedOf ⟨⟨H.popped.advanced,.seek,L.add (rowBook 0)⟩,t,6 + k,[],
      (by rw [succ_resume,if_neg (by omega)]; unfold rootNext
          rw [rootRest_zero (H := H.popped) c01,show H.popped.rootChain l = [] from xn]; rfl),rfl,?_,
      ⟨⟨at1,advInv H L inv,sh'⟩,by intro e; cases e⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H.popped) (by rw [pact]) (by rw [pact]; exact hc2)
        (by rw [pact,pt]; exact bd)
      rw [remaining_popped] at this
      exact lex3_fst (show remaining l H.popped.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = [] ++ y :: W := by
      rw [xe]; rfl
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [xe]; simp
    have roomP := at0.real.room _ (by omega) pl1
    obtain ⟨_,ynz⟩ := tagged_link pl1 roomP ym
    have sh' : Shape l (H.popped.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [po]; show H.popped.top.step = _; rw [pt]) split'
        (by unfold Heap.cursored; rw [po]) ynz
    have ym' : y ∈ tagged l (H.popped.frame (H.popped.pa 1)) (H.popped.pa 1) H.popped.rootTag := ym
    refine taggedOf ⟨⟨H.popped.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,6 + k,[],
      (by rw [succ_resume,if_neg (by omega)]; unfold rootNext
          rw [rootRest_zero (H := H.popped) c01,show H.popped.rootChain l = y :: W from xe]; rfl),rfl,?_,
      ⟨⟨.inr (a.hit ym' realT tpc x4' x17 x18 sh'),hitInv H L _ inv,trivial⟩,fun _ => .inr (a.hit ym' realT tpc x4' x17 x18 sh')⟩,pre,trace,?_⟩
    · refine lex3_snd ?_ (by simp [rank,weight])
      change remaining l (H.popped.cursored _) = remaining l H
      rw [remaining_cursored,remaining_popped]
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

private theorem awayRoot {c : Config}
    (d : Det l I h (RootHit l I) Inv c s)
    (away : (succ l I h c).phase = .stopped → (succ l I h c).H.active ≠ 1) :
    TaggedDet l I h Inv c s := by
  obtain ⟨lt,t,k,real,pre,tr,b⟩ := d
  refine ⟨lt,t,k,⟨real.1,?_⟩,pre,tr,b⟩
  intro done
  rcases (stopped_out done real).1 with miss | hit
  · exact .inl ⟨away done,miss.1,miss.2.1⟩
  · exact .inr hit

private theorem rowLive (l : Layer) (G : Heap) (i : ℕ) (L : Ledger) :
    (rowNext l G i L).phase ≠ .stopped := by
  unfold rowNext
  split <;> intro eq <;> cases eq

private theorem taggedRule {c : Config} (B : Books l Inv)
    (r : Real l I (RootHit l I) Inv c s) (nd : c.phase ≠ .stopped) :
    TaggedDet l I h Inv c s := by
  obtain ⟨H,ph,L⟩ := c
  have old : Det l I h (RootHit l I) Inv ⟨H,ph,L⟩ s :=
    (detPhases (I := I) (h := h) (Offer := RootHit l I) B (fun _ _ x => x)).rule
      ⟨H,ph,L⟩ s ⟨r,fun eq => absurd eq nd⟩ nd
  cases ph with
  | seek =>
    apply awayRoot old
    rw [succ_seek]
    unfold seekNext
    cases hc : seekCase l H with
    | full =>
      intro _ one
      change H.active = 1 at one
      unfold seekCase at hc
      rw [if_pos one] at hc
      split at hc <;> cases hc
    | _ => intro eq; cases eq
  | tip =>
    apply awayRoot old
    rw [succ]
    intro eq
    cases eq
  | matched li ri =>
    have deep : 2 ≤ H.active := (show MatchAt l I H s li ri from r.1).deep
    apply awayRoot old
    rw [succ_matched]
    unfold matchedNext
    split
    · intro eq; cases eq
    split
    · intro eq; cases eq
    · intro _
      change H.active ≠ 1
      omega
  | row =>
    by_cases d : 2 ≤ H.active
    · apply awayRoot old
      rw [succ_row,if_pos d]
      exact fun eq => absurd eq (rowLive _ _ _ _)
    · have lo : 1 ≤ H.active := r.1.1.active.1
      exact taggedRow B.rootAdv B.rootHit r (by omega)
  | resume n =>
    by_cases d : 4 ≤ H.active
    · apply awayRoot old
      rw [succ_resume,if_pos d]
      exact fun eq => absurd eq (rowLive _ _ _ _)
    · exact taggedResume B.rootResAdv B.rootResHit r (by omega)
  | stopped => exact absurd rfl nd

theorem taggedStep :
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState),
    Books l Inv → Real l I (RootHit l I) Inv c s →
    c.phase ≠ .stopped →
    let d := succ l I h c
    ∃ t k, taggedReal l I Inv d t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      k + c.L.steps ≤ d.L.steps := by
  intro l I h Inv c s B real nd
  exact (taggedRule (h := h) B real nd).2

private theorem taggedPrefix (B : Books l Inv) (n : ℕ) (c : Config)
    (real : taggedReal l I Inv c s)
    (early : ∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) :
    ∃ t k, taggedReal l I Inv ((succ l I h)^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
      k + c.L.steps ≤ ((succ l I h)^[n] c).L.steps ∧
      ∀ p : Place, I.tree.toNat = treeNumber p l → heapAllowed p l (trail l I h c n) := by
  induction n generalizing c s with
  | zero =>
    exact ⟨s,0,real,Prefix.refl,TracePrefix.refl,by simp,by intro p _ q mem; cases mem⟩
  | succ n ih =>
    obtain ⟨u,i,nextReal,pre,tr,cost⟩ := taggedStep l I h Inv c s B real.1
      (early 0 (Nat.zero_lt_succ n))
    have smaller : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact early (m+1) (Nat.succ_lt_succ hm)
    obtain ⟨t,j,out,more,tail,bound,allowed⟩ := ih (s := u) (c := succ l I h c) nextReal smaller
    rw [Function.iterate_succ_apply,trail]
    refine ⟨t,i+j,out,pre.trans more,tr.trans tail,by omega,?_⟩
    intro p tree q mem
    exact (List.mem_append.mp mem).elim
      (phaseAllowed p l I h c s tree real.1.1 q) (allowed p tree q)

theorem taggedSearch :
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (H : Heap) (L : Ledger) (s : MachineState),
    Books l Inv → AtSeek l I H s → Inv H L → Shape l H none →
    let c : Config := ⟨H,.seek,L⟩
    ∃ n t k, ((succ l I h)^[n] c).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) ∧
      taggedReal l I Inv ((succ l I h)^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
      k + L.steps ≤ ((succ l I h)^[n] c).L.steps ∧
      ∀ p : Place, I.tree.toNat = treeNumber p l →
        heapAllowed p l (trail l I h c n) := by
  intro l I h Inv H L s B at0 inv sh
  let c : Config := ⟨H,.seek,L⟩
  obtain ⟨n,_,_,done,early,_⟩ := search_det (h := h) B at0 inv sh
  have init : taggedReal l I Inv c s :=
    ⟨⟨at0,inv,sh⟩,by intro eq; cases eq⟩
  obtain ⟨t,k,out⟩ := taggedPrefix B n c init early
  exact ⟨n,t,k,done,early,out⟩

#print axioms awayRoot
#print axioms taggedRule
#print axioms taggedStep
#print axioms taggedSearch
end Alias29.U2752.LogHeap.Logical.Traverse
