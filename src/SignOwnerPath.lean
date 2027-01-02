import SignOwnerPathLoop

/-! From a selected owner-tree return to the opening routine. -/

namespace Alias29.U2752.Signer.Scan.OwnerPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (word dst)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {l : Height} {s t : MachineState} {k r : Nat} {p : Pairs}

abbrev status.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 4#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 4#64) (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem status : (symRun {} [0x00400313,0x00651463] 0x1000 2) = some status.res := by rfl
abbrev hit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x10) (.c 0#64) (.c 0x1008#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem hit : (symRun {} [0x00051463] 0x1000 1) = some hit.res := by rfl

private theorem dispatch (pc : s.pc = resume l) (ok : s.getReg .x10 = 1) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = entry l ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x17 = s.getReg .x17 ∧ t.getReg .x18 = s.getReg .x18 ∧ t.mem = s.mem := by
  have a : CodeAt image (resume l) [0x00400313,0x00651463] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have b : CodeAt image (resume l + 12) [0x00051463] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have go := symRun_reloc status rfl a s pc True.intro
  let u := status.res.st.toState s (status.res.pc.eval s + (resume l - 0x1000))
  have dest : u.pc = resume l + 12 := by
    change (if (s.getReg .x10 != 4) then 0x100c#64 else 0x1008) + (resume l - 0x1000) = _
    rw [ok]; cases l <;> rfl
  have more := symRun_reloc hit rfl b u dest True.intro
  refine ⟨_,go.trans more,?_,rfl,rfl,rfl,rfl⟩
  change (if (s.getReg .x10 != 0) then 0x1008#64 else 0x1004) + (resume l + 12 - 0x1000) = _
  rw [ok]; cases l <;> rfl

abbrev store.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x2)), 56#64⟩, (.reg .x22))], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8]⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem store : (symRun {} [0x03613c23] 0x1000 1) = some store.res := by rfl

private theorem exitPath (pc : s.pc = atOp l 25) :
    Steps image s 1 1 (s.setPC 0x73b4) := by
  have c : CodeAt image (atOp l 25) [endJump l] := by
    have q := CodeAt.sub (body_at l) 25 1 (by cases l <;> decide)
    cases l <;> exact q
  let off : BitVec 21 := byHeight l 0x174 0xbc 4
  have op : fetch image s = some (.base (.JAL .x0 off)) := by
    refine (c.fetch s pc).trans ?_
    cases l <;> rfl
  have step : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := rfl
  rw [pc,show atOp l 25 + signExtend21 off = 0x73b4 by cases l <;> rfl] at step
  exact .step op step (.refl _)

private theorem finish (pc : s.pc = atOp l 24) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x73b4 ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x17 = s.getReg .x17 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getMem 0x1908 = s.getReg .x22 ∧
      ∀ x, x ≠ 0x1908 → t.getMem x = s.getMem x := by
  have code : CodeAt image (atOp l 24) [0x03613c23] :=
    shared l 24 1 (by intro a; cases a <;> rfl) (by decide)
  have q := symRun_reloc store rfl code s pc (by
    simp only [Result.obligs,store.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
  let u := store.res.st.toState s (store.res.pc.eval s + (atOp l 24 - 0x1000))
  have h : u.pc = atOp l 25 := by cases l <;> rfl
  refine ⟨_,q.trans (exitPath h),rfl,base,rfl,rfl,rfl,?_,?_⟩
  · change (store.res.toState s).getMem 0x1908 = _
    simp only [Result.toState_getMem,store.res,memEval,Addr.eval,E.eval,base]
    rfl
  · intro x hx
    change (store.res.toState s).getMem x = _
    apply Result.toState_getMem_frame
    simp only [store.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y rfl
    simp only [Addr.eval,E.eval,base]
    exact hx

structure Output (l : Height) (r k : Nat) (p : Pairs) (s t : MachineState) : Prop where
  pc : t.pc = 0x73b4
  base : t.getReg .x2 = 0x18d0
  child : t.getReg .x17 = chosen r 0 p
  other : t.getReg .x18 = sibling r 0 p
  cursor : t.getReg .x22 = dst (k+height l)
  path : t.getMem 0x1908 = dst (k+height l)
  strip : Strip l r 0 k (top l) p s t
  frame : ∀ x, x ≠ 0x1908 → Untouched k (height l) x → t.getMem x = s.getMem x

theorem Output.matches (out : Output l r k p s t) (hk : k ≤ 32) :
    t.getReg .x22 = 0x70d80 ↔ k + height l = 36 := by
  have room : k+height l ≤ 38 := by unfold height; have := bound l; omega
  rw [out.cursor,← BitVec.toNat_inj,dst_nat room,show (0x70d80 : Word).toNat = 0x70d80 from rfl]
  omega

theorem Output.keep (out : Output l r k p s t) (hk : k ≤ 32) (x : Word)
    (hx : RetryWord x ∨ Bitmap.Region x) : t.getMem x = s.getMem x := by
  have room : k+height l ≤ 38 := by unfold height; have := bound l; omega
  have sz := dst_nat (k := k) (by omega)
  have lo := dst_nat room
  have hmin : 0x70000 ≤ (dst (k+height l)).toNat := by omega
  have pres : x ≠ 0x1908 ∧ (x.toNat < (dst (k+height l)).toNat ∨ (dst k).toNat ≤ x.toNat) := by
    rcases hx with (hx|hi)|region
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,.inl ?_⟩ <;>
        exact Nat.lt_of_lt_of_le (by decide) hmin
    · exact ⟨by rintro rfl; exact absurd hi (by decide),by omega⟩
    · exact ⟨by rintro rfl; exact absurd region (by unfold Bitmap.Region; decide),by unfold Bitmap.Region at region; omega⟩
  exact out.frame x pres.1 (untouched_of_outside room x pres.2)

/-- The path routine can fill up to 38 fields before opening checks
the cursor. The caller's strip has at most 32 earlier fields. -/
theorem after_dispatch (pc : s.pc = entry l) (base : s.getReg .x2 = 0x18d0)
    (row : s.getMem 4368 = word r) (path : s.getMem 0x1908 = dst k) (hk : k ≤ 32)
    (left : s.getReg .x17 = (p (top l)).1) (right : s.getReg .x18 = (p (top l)).2)
    (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 670*height l+3 ∧ c ≤ 676*height l+3 ∧
      Output l r k p s t := by
  have room : k+height l ≤ 38 := by unfold height; have := bound l; omega
  obtain ⟨v,go,cur,mem⟩ := start pc base row path left right
  have same : Frame k (height l) s v := fun x _ => congrFun mem x
  obtain ⟨u,n,c,body,lim,clim,down,frame,strip⟩ := iterate (i := 0) (k := k) (top l)
    cur (Nat.zero_add _) room (same.trail room tr) (same.table room table)
  obtain ⟨t,last,tp,tb,tc,to',td,path',keep⟩ := finish (down.pc.trans (if_pos rfl)) down.base
  refine ⟨_,5+n+2,5+c+2,(go.trans body).trans last,by unfold height; omega,
    by unfold height; omega,tp,tb,tc.trans down.child,to'.trans down.other,
    td.trans down.dest,path'.trans down.dest,?_,
    fun x hx h => (keep x hx).trans ((frame x h).trans (congrFun mem x))⟩
  intro q hq
  have kq : k+q+1 ≤ 38 := by unfold height at room; omega
  have eq := dst_nat kq
  have lo : dst (k+q+1) ≠ 0x1908 := by
    rw [ne_eq,← BitVec.toNat_inj,show (0x1908 : Word).toNat = 0x1908 from rfl]
    omega
  have hi : dst (k+q+1)+8 ≠ 0x1908 := by
    rw [ne_eq,← BitVec.toNat_inj,show (0x1908 : Word).toNat = 0x1908 from rfl,
      BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl]
    omega
  rw [keep _ lo,keep _ hi,strip q hq,same.record_eq room tr _ (Nat.sub_le _ _)]

/-- Return code one selects the two pointers in x17 and x18. -/
theorem to_opening (pc : s.pc = resume l) (ok : s.getReg .x10 = 1) (base : s.getReg .x2 = 0x18d0)
    (row : s.getMem 4368 = word r) (path : s.getMem 0x1908 = dst k) (hk : k ≤ 32)
    (left : s.getReg .x17 = (p (top l)).1) (right : s.getReg .x18 = (p (top l)).2)
    (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 670*height l+6 ∧ c ≤ 676*height l+6 ∧
      Output l r k p s t := by
  obtain ⟨u,go,up,ub,ul,ur,mem⟩ := dispatch pc ok
  have same : Frame k 0 s u := fun x _ => congrFun mem x
  have room : k+0 ≤ 38 := by omega
  obtain ⟨t,n,c,body,nc,cc,out⟩ := after_dispatch up (ub.trans base)
    ((congrFun mem 4368).trans row) ((congrFun mem 0x1908).trans path) hk
    (ul.trans left) (ur.trans right) (same.trail room tr) (same.table room table)
  refine ⟨_,3+n,3+c,go.trans body,by omega,by omega,out.pc,out.base,out.child,out.other,
    out.cursor,out.path,?_,fun x hx h => (out.frame x hx h).trans (congrFun mem x)⟩
  intro q hq
  rw [out.strip q hq,same.record_eq room tr _ (Nat.sub_le _ _)]

#print axioms to_opening
#print axioms Output.matches

end Alias29.U2752.Signer.Scan.OwnerPath
