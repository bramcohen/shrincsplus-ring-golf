import SignLowerWalk
import SignHistoryRetry

/-! Divide the leaf sibling for the next target. Write the carry,
selected nonce and path cursor, stopping before the reveal routine. -/
namespace Alias29.U2752.Signer.Scan.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (divmod128_64_spec)
open HT3 (word value low high regs encoded test upper quotient)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

section
variable {l : Layer} {s t : MachineState} {r : Nat} {p : Pairs} {m d x y z : Word}

abbrev begin2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1d40#64), r12 := (.c 0xd9a1#64) }, [], []⟩, (.c 0x151c#64), .jump, 3, 3⟩
theorem begin2 : (symRun {} ((carry .ht2).take 3) 0x1d34 3) = some begin2.res := by rfl
abbrev begin1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1ee4#64), r12 := (.c 0xd90b#64) }, [], []⟩, (.c 0x151c#64), .jump, 3, 3⟩
theorem begin1 : (symRun {} ((carry .ht1).take 3) 0x1ed8 3) = some begin1.res := by rfl
abbrev begin0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x202c#64), r12 := (.c 0xd47e#64) }, [], []⟩, (.c 0x151c#64), .jump, 3, 3⟩
theorem begin0 : (symRun {} ((carry .ht0).take 3) 0x2020 3) = some begin0.res := by rfl
abbrev save2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x70d50#64) }, [(⟨(some (.reg .x2)), 32#64⟩, (.reg .x12)), (⟨none, 0x70d58#64⟩, (.reg .x11)), (⟨none, 0x70d50#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.c 0x1d54#64), .fuel, 5, 5⟩
theorem save2 : (symRun {} (((carry .ht2).drop 3).take 5) 0x1d40 5) = some save2.res := by rfl
abbrev save1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x70d38#64) }, [(⟨(some (.reg .x2)), 32#64⟩, (.reg .x12)), (⟨none, 0x70d40#64⟩, (.reg .x11)), (⟨none, 0x70d38#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.c 0x1ef8#64), .fuel, 5, 5⟩
theorem save1 : (symRun {} (((carry .ht1).drop 3).take 5) 0x1ee4 5) = some save1.res := by rfl
abbrev save0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x70d20#64) }, [(⟨(some (.reg .x2)), 32#64⟩, (.reg .x12)), (⟨none, 0x70d28#64⟩, (.reg .x11)), (⟨none, 0x70d20#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.c 0x2040#64), .fuel, 5, 5⟩
theorem save0 : (symRun {} (((carry .ht0).drop 3).take 5) 0x202c 5) = some save0.res := by rfl
abbrev end2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  ⟨⟨{ RegFile.init with r7 := e2, r8 := (.c 0x70cc0#64) }, [(⟨(some (.reg .x2)), 56#64⟩, (.reg .x22)), (⟨none, 0x70cc0#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 16#64⟩ 4]⟩, (.c 0x1d68#64), .fuel, 5, 5⟩
theorem end2 : (symRun {} ((carry .ht2).drop 8) 0x1d54 5) = some end2.res := by rfl
abbrev end1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  ⟨⟨{ RegFile.init with r7 := e2, r8 := (.c 0x70ca8#64) }, [(⟨(some (.reg .x2)), 56#64⟩, (.reg .x22)), (⟨none, 0x70ca8#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 16#64⟩ 4]⟩, (.c 0x1f0c#64), .fuel, 5, 5⟩
theorem end1 : (symRun {} ((carry .ht1).drop 8) 0x1ef8 5) = some end1.res := by rfl
abbrev end0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  ⟨⟨{ RegFile.init with r7 := e2, r8 := (.c 0x70c90#64) }, [(⟨(some (.reg .x2)), 56#64⟩, (.reg .x22)), (⟨none, 0x70c90#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 16#64⟩ 4]⟩, (.c 0x2054#64), .fuel, 5, 5⟩
theorem end0 : (symRun {} ((carry .ht0).drop 8) 0x2040 5) = some end0.res := by rfl

private theorem invokeCarry (pc : s.pc = atOp l 23) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = atOp l 26 ∧ regs t = regs s ∧
      t.mem = s.mem ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = word (divisor l) := by
  have code := CodeAt.sub (carry_at l) 0 3 (by cases l <;> decide)
  cases l
  · exact ⟨_,symRun_sound begin2 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound begin1 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound begin0 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Carry (l : Layer) (x y z : Word) (s t : MachineState) : Prop where
  pc : t.pc = atOp l 31
  base : t.getReg .x2 = 0x18d0
  child : t.getReg .x17 = s.getReg .x17
  dest : t.getReg .x22 = s.getReg .x22
  lo : t.getMem (carrySlot l) = x
  hi : t.getMem (carrySlot l + 8) = y
  target : t.getMem 0x18f0 = z
  frame : ∀ a, a ∉ [carrySlot l,carrySlot l + 8,0x18f0] → t.getMem a = s.getMem a

private theorem save (pc : s.pc = atOp l 26) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 5 5 t ∧ Carry l (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) s t := by
  have code := CodeAt.sub (carry_at l) 3 5 (by cases l <;> decide)
  cases l
  · refine ⟨_,symRun_sound save2 code s pc ?_,rfl,base,rfl,rfl,?_,?_,?_,?_⟩
    · simp only [Result.obligs,save2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide
    all_goals try
      simp only [Result.toState_getMem,save2.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [save2.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)
  · refine ⟨_,symRun_sound save1 code s pc ?_,rfl,base,rfl,rfl,?_,?_,?_,?_⟩
    · simp only [Result.obligs,save1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide
    all_goals try
      simp only [Result.toState_getMem,save1.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [save1.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)
  · refine ⟨_,symRun_sound save0 code s pc ?_,rfl,base,rfl,rfl,?_,?_,?_,?_⟩
    · simp only [Result.obligs,save0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide
    all_goals try
      simp only [Result.toState_getMem,save0.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [save0.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)

def nonce (s : MachineState) (a : Word) :=
  (extractWord32 (s.getMem (a+16)) 0).zeroExtend 64

structure End (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = exitPC l
  base : t.getReg .x2 = 0x18d0
  leafNonce : t.getMem (nonceSlot l) = nonce s (s.getReg .x17)
  path : t.getMem 0x1908 = s.getReg .x22
  frame : ∀ a, a ∉ [nonceSlot l,0x1908] → t.getMem a = s.getMem a

private theorem finishAt (pc : s.pc = atOp l 31) (base : s.getReg .x2 = 0x18d0)
    (valid : Cell (s.getReg .x17)) :
    ∃ t, Steps image s 5 5 t ∧ End l s t := by
  have code := CodeAt.sub (carry_at l) 8 5 (by cases l <;> decide)
  have readValid : accessValid (s.getReg .x17 + 16#64) 4 = true := by
    unfold Cell at valid
    simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (s.getReg .x17).toNat + 16 < 2^64)]
    omega
  cases l
  · refine ⟨_,symRun_sound end2 code s pc ?_,rfl,base,?_,?_,?_⟩
    · simp only [Result.obligs,end2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      exact ⟨by decide,valid.2.2,readValid⟩
    all_goals try
      simp only [Result.toState_getMem,end2.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [end2.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)
  · refine ⟨_,symRun_sound end1 code s pc ?_,rfl,base,?_,?_,?_⟩
    · simp only [Result.obligs,end1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      exact ⟨by decide,valid.2.2,readValid⟩
    all_goals try
      simp only [Result.toState_getMem,end1.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [end1.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)
  · refine ⟨_,symRun_sound end0 code s pc ?_,rfl,base,?_,?_,?_⟩
    · simp only [Result.obligs,end0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      exact ⟨by decide,valid.2.2,readValid⟩
    all_goals try
      simp only [Result.toState_getMem,end0.res,memEval,Addr.eval,E.eval,base]
      rfl
    intro a hx
    apply Result.toState_getMem_frame
    simp only [end0.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)

def label (l : Layer) (r : Nat) (p : Pairs) (s : MachineState) :=
  let a := sibling l r 0 p
  value (s.getMem a) (s.getMem (a+8))

structure Finish (l : Layer) (r : Nat) (p : Pairs) (d : Word) (s t : MachineState) : Prop where
  pc : t.pc = exitPC l
  base : t.getReg .x2 = 0x18d0
  lo : t.getMem (carrySlot l) = low (label l r p s / divisor l)
  hi : t.getMem (carrySlot l + 8) = high (label l r p s / divisor l)
  target : t.getMem 0x18f0 = word (label l r p s % divisor l)
  leafNonce : t.getMem (nonceSlot l) = nonce s (chosen l r 0 p)
  path : t.getMem 0x1908 = d
  frame : ∀ a, a ∉ [carrySlot l,carrySlot l+8,0x18f0,nonceSlot l,0x1908] → t.getMem a = s.getMem a

theorem Loaded.finish (cur : Loaded l r 0 p m d s) (valid : Cell (chosen l r 0 p)) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 661 ∧ c ≤ 667 ∧ Finish l r p d s t := by
  obtain ⟨v,go,pc,link,reg,vm,x,y,h⟩ := invokeCarry (cur.pc.trans (if_pos rfl))
  obtain ⟨u,n,c,nc,cc,run,ret,lo,hi,z,keep,mem⟩ := divmod128_64_spec HT3.divide_at v pc
    _ _ (divisor l) (by cases l <;> decide) (by cases l <;> decide) (x.trans cur.lo) (y.trans cur.hi) h
  have up : u.pc = atOp l 26 := ret.trans (by rw [link]; cases l <;> decide)
  have same := (HT3.div_regs keep).trans reg
  simp only [regs,Prod.mk.injEq] at same
  obtain ⟨base,child,_,_,_,dest⟩ := same
  obtain ⟨w,put,out⟩ := save up (base.trans cur.base)
  have leaf := out.child.trans (child.trans cur.child)
  obtain ⟨t,last,endState⟩ := finishAt out.pc out.base (by rw [leaf]; exact valid)
  have earlier (a : Word) (ha : a ∉ [carrySlot l,carrySlot l+8,0x18f0]) : w.getMem a = s.getMem a :=
    (out.frame a ha).trans ((mem a).trans (congrFun vm a))
  have read : nonce w (w.getReg .x17) = nonce s (chosen l r 0 p) := by
    unfold nonce
    rw [leaf,earlier _ ?_]
    · have high : 0x80000 ≤ (chosen l r 0 p + 16).toNat := by
        unfold Cell at valid
        rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl]
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (e|e|e) <;> rw [e] at high <;> cases l <;> exact absurd high (by decide)
  refine ⟨_,3+n+5+5,3+c+5+5,((go.trans run).trans put).trans last,by omega,by omega,
    endState.pc,endState.base,?_,?_,?_,endState.leafNonce.trans read,
    endState.path.trans (out.dest.trans (dest.trans cur.dest)),?_⟩
  · exact (endState.frame (carrySlot l) (by cases l <;> decide)).trans (out.lo.trans lo)
  · exact (endState.frame (carrySlot l+8) (by cases l <;> decide)).trans (out.hi.trans hi)
  · exact (endState.frame 0x18f0 (by cases l <;> decide)).trans (out.target.trans z)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
    obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := ha
    refine (endState.frame a ?_).trans (earlier a ?_)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨a₃,a₄⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨a₀,a₁,a₂⟩

#print axioms Loaded.finish

end

/-! From a successful HT2, HT1 or HT0 tree to the corresponding
reveal. The path result is expressed relative to the selected tree
and incoming path cursor, including all earlier fields. -/

section
open HT3 (dst)
variable {l : Layer} {s t u : MachineState} {r k : Nat} {p : Pairs}

def Protected (l : Layer) (k : Nat) (a : Word) : Prop :=
  (a.toNat < 0x70de0 ∨ (dst k).toNat ≤ a.toNat) ∧
    a ∉ [carrySlot l,carrySlot l+8,0x18f0,nonceSlot l,0x1908]

structure Output (l : Layer) (r k : Nat) (p : Pairs) (s t : MachineState) : Prop where
  pc : t.pc = exitPC l
  base : t.getReg .x2 = 0x18d0
  strip : Strip l r 0 k (depth l r) p s t
  lo : t.getMem (carrySlot l) = low (label l r p s / divisor l)
  hi : t.getMem (carrySlot l+8) = high (label l r p s / divisor l)
  target : t.getMem 0x18f0 = word (label l r p s % divisor l)
  leafNonce : t.getMem (nonceSlot l) = nonce s (chosen l r 0 p)
  path : t.getMem 0x1908 = dst (k + depth l r)
  frame : ∀ a, Protected l k a → t.getMem a = s.getMem a

private theorem combine (tr : Trail l r p s) (room : k + depth l r ≤ 32)
    (mid : Frame k s u) (strip : Strip l r 0 k (depth l r) p s u)
    (done : Finish l r p (dst (k+depth l r)) u t) : Output l r k p s t := by
  have labelEq : label l r p u = label l r p s := by
    have keep := mid.read (by omega) (tr.other 0 (Nat.zero_le _))
    unfold label
    dsimp only
    rw [keep.1,keep.2.1]
  have nonceEq : nonce u (chosen l r 0 p) = nonce s (chosen l r 0 p) := by
    unfold nonce
    rw [(mid.read (by omega) (tr.child 0 (Nat.zero_le _))).2.2]
  have above (a : Word) (ha : 0x70de0 ≤ a.toNat) : t.getMem a = u.getMem a := by
    apply done.frame
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e) <;> rw [e] at ha <;> cases l <;> exact absurd ha (by decide)
  refine ⟨done.pc,done.base,?_,?_,?_,?_,done.leafNonce.trans nonceEq,done.path,
    fun a ha => (done.frame a ha.2).trans (mid a ha.1)⟩
  · intro q hq
    have eq := dst_nat (k := k+q+1) (by omega)
    have high : 0x70de0 ≤ (dst (k+q+1) + 8).toNat := by
      rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [above (dst (k+q+1)) (by omega),above _ high,strip q hq]
  · rw [done.lo,labelEq]
  · rw [done.hi,labelEq]
  · rw [done.target,labelEq]

theorem Output.keep (out : Output l r k p s t) (hk : k ≤ 32) (x : Word)
    (hx : RetryWord x ∨ Bitmap.Region x) : t.getMem x = s.getMem x := by
  apply out.frame
  have d := dst_nat hk
  rcases hx with (hx|hi)|region
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨.inl (by decide),?_⟩ <;>
      cases l <;> decide
  all_goals
    try unfold Bitmap.Region at region
    have bound : (0x58000 ≤ x.toNat ∧ x.toNat < 0x70000) ∨ 0xff6000 ≤ x.toNat := by omega
    refine ⟨by omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e) <;> rw [e] at bound <;> cases l <;> exact absurd bound (by decide)

/-- Starting immediately after the successful result dispatch, use
the two returned pointers to emit the path and reach the reveal. -/
theorem to_reveal_framed (pc : s.pc = entry l) (base : s.getReg .x2 = 0x18d0)
    (hr : r < limit l) (row : s.getMem (rowSlot l) = word r) (path : s.getMem 0x1908 = dst k)
    (room : k + depth l r ≤ 32) (left : s.getReg .x17 = (p (depth l r)).1)
    (right : s.getReg .x18 = (p (depth l r)).2) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*depth l r+679 ∧ c ≤ 699*depth l r+685 ∧
      Output l r k p s t ∧ HT3.PathFrame s t := by
  obtain ⟨v,a,go,cap,cur,mem⟩ := start pc base hr row path left right
  have same : Frame k s v := fun x _ => congrFun mem x
  obtain ⟨u,n,c,body,lim,clim,loaded,mid,preserved,strip⟩ := iterate_framed (i := 0) (k := k) (depth l r)
    cur (Nat.zero_add _) room (same.trail (by omega) tr) (same.table (by omega) table)
  obtain ⟨t,b,d,last,bc,dc,done⟩ := loaded.finish (tr.child _ (Nat.zero_le _))
  have frame : Frame k s u := fun x hx => (mid x hx).trans (congrFun mem x)
  have first : Strip l r 0 k (depth l r) p s u := by
    intro q hq
    rw [strip q hq]
    have := depth_bound l r
    exact same.record_eq (by omega) tr (by omega) (by omega)
  refine ⟨_,a+n+b,a+c+d,(go.trans body).trans last,by omega,by omega,combine tr room frame first done,?_⟩
  intro x high away
  refine (done.frame x ?_).trans ((preserved x high away).trans (congrFun mem x))
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd high (by decide)

theorem to_reveal (pc : s.pc = entry l) (base : s.getReg .x2 = 0x18d0)
    (hr : r < limit l) (row : s.getMem (rowSlot l) = word r) (path : s.getMem 0x1908 = dst k)
    (room : k + depth l r ≤ 32) (left : s.getReg .x17 = (p (depth l r)).1)
    (right : s.getReg .x18 = (p (depth l r)).2) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*depth l r+679 ∧ c ≤ 699*depth l r+685 ∧
      Output l r k p s t := by
  obtain ⟨t,n,c,go,cap,cycles,out,_⟩ := to_reveal_framed pc base hr row path room left right tr table
  exact ⟨t,n,c,go,cap,cycles,out⟩

#print axioms to_reveal_framed
#print axioms to_reveal

end

end Alias29.U2752.Signer.Scan.Lower
