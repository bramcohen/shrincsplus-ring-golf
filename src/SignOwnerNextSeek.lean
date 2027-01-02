import SignOwnerFirstPacket

/-! The shared parent's step two selects its left child. When a pair
was inserted the grandparent instead obtains its first draw. Its
empty partner range advances it to step one and the right subtree. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek
variable {h : Height} {s t u : MachineState} {q : Hash} {p b d : Word}

structure OpenNode (s : MachineState) (p b : Word) : Prop where
  room : (word s p 4).ult (word s p 8) = true
  left : word s p 16 = b

theorem OpenNode.keep (a : OpenNode s p b)
    (keep : ∀ k : Word, k.toNat ≤ 16 → t.getMem (p+k) = s.getMem (p+k)) : OpenNode t p b := by
  constructor
  · unfold word
    rw [keep _ (by decide),keep _ (by decide)]
    exact a.room
  · rw [word,keep _ (by decide)]; exact a.left

structure Fork (h : Height) (s : MachineState) : Prop where
  parent : OpenNode s h.parentPtr (atByte h.firstFrame)
  outer : OpenNode s h.grand h.parentPtr
  step : s.getMem (h.grand+24) = 0

private theorem openNode {i : Nat} {a c : Word}
    (f : Face i false a c 0 s) (ptr : p = framePtr i)
    (space : (extend a).ult (extend (a+c)) = true)
    (left : extend (child i false) = b) : OpenNode s p b := by
  rw [ptr]
  have x : word s (framePtr i) 4 = extend a := congrArg (BitVec.zeroExtend 64) f.finish
  have y : word s (framePtr i) 8 = extend (a+c) := congrArg (BitVec.zeroExtend 64) f.limit
  exact ⟨by rw [x,y]; exact space,(congrArg (BitVec.zeroExtend 64) f.left).trans left⟩

theorem Installed.fork (e : Installed h s) : Fork h s := by
  have rows := e.firsts.2
  cases h <;> simp only [capacity,List.cons_append,List.nil_append,Firsts] at rows
  · exact ⟨openNode rows.2.2.2.1 rfl rfl rfl,openNode rows.2.2.1 rfl rfl rfl,rows.2.2.1.step⟩
  · exact ⟨openNode rows.2.2.2.2.1 rfl rfl rfl,openNode rows.2.2.2.1 rfl rfl rfl,rows.2.2.2.1.step⟩
  · exact ⟨openNode rows.2.2.2.2.2.1 rfl rfl rfl,openNode rows.2.2.2.2.1 rfl rfl rfl,
      rows.2.2.2.2.1.step⟩

theorem Fork.keep (a : Fork h s) (mem : ∀ x, Ancestor h x → t.getMem x = s.getMem x) : Fork h t := by
  have ok (p : Word) (lo : 0x101000 ≤ p.toNat) (hi : p.toNat ≤ h.parentPtr.toNat)
      (k : Word) (hk : k.toNat ≤ 16) : t.getMem (p+k) = s.getMem (p+k) := by
    have bound : h.parentPtr.toNat + 24 < h.firstFrame ∧ h.firstFrame < 2^64 := by cases h <;> decide
    have val : (p+k).toNat = p.toNat+k.toNat := BitVec.toNat_add_of_lt (by omega)
    apply mem
    refine ⟨by omega,by omega,?_⟩
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by change h.parentPtr.toNat + 24 < 2^64; omega),
      show (24 : Word).toNat = 24 from rfl] at val
    omega
  exact ⟨a.parent.keep (ok _ (by cases h <;> decide) le_rfl),
    a.outer.keep (ok _ (by cases h <;> decide) (by cases h <;> decide)),
    (mem _ (by cases h <;> unfold Ancestor <;> decide)).trans a.step⟩

theorem Fork.menu {f a : Nat} (r : Fork h s) (e : OwnerMenu.Entry s p f a 0)
    (out : OwnerMenu.Result q s u t p f a 0) (after : h.firstFrame ≤ f) : Fork h t := by
  apply r.keep
  rintro x ⟨lo,hi,_⟩
  have := e.apart
  exact out.frame x (e.outside x (by omega)) (by omega) (.inl (by omega))
    (fun i eq => by cases eq)

/-- A fresh lazy join selects a child based on step parity. -/
theorem OpenNode.turn (a : OpenNode s p b) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = p) (span : Span p 64) (root : s.getReg .x6 = 0x101040)
    (pass : s.getReg .x7 = 0) (ne : p ≠ 0x101040) (live : b ≠ 0)
    (state : s.getMem (p+24) = d) (small : d = 1 ∨ d = 2) :
    ∃ t, Steps image s 18 18 t ∧ t.pc = h.seek ∧
      t.getReg .x4 = b + TopSeek.offset d ∧ Kept s t := by
  obtain ⟨u,go,here,pos,k⟩ := h.site.seek pc (by rw [ptr]; exact span)
  have nr : TopSeek.root s = false := by rw [TopSeek.root,ptr,root]; exact beq_eq_false_iff_ne.mpr ne
  have room : full s = false := by rw [full,field,field,ptr,a.room]; rfl
  have lf : tip s = false := by rw [tip,field,ptr,a.left]; exact beq_eq_false_iff_ne.mpr live
  simp only [seekCost,OwnerSeek.seekPC,nr,room,lf,Bool.false_eq_true,if_false] at go here
  rw [ptr] at pos
  obtain ⟨t,run,next,pre⟩ := h.site.shared.join here (by rw [pos]; exact span)
  have mem : u.getMem (p+24) = d := (congrFun k.mem _).trans state
  have idx : field u 24 = d := by
    rw [field,pos,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,mem]
    rcases small with rfl|rfl <;> rfl
  have empty : field u 28 = 0 := by
    rw [field,pos,word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,mem]
    rcases small with rfl|rfl <;> rfl
  have inactive : TopSeek.live u = false := by rw [TopSeek.live,empty]; rfl
  have lazy : batch u = false := by rw [batch,k.regs _ (by decide),pass]; rfl
  have node := pre.frame
  simp only [joinCost,joinPC,inactive,lazy,Bool.false_eq_true,Bool.false_or,if_false] at run next node
  have left := (a.keep (t := u) (fun x _ => congrFun k.mem _)).left
  rw [draw,idx,field,pos,left] at node
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨_,go.trans run,next,node,k.trans pre.toKept⟩

structure OuterStep (h : Height) (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  step : t.getMem (h.grand+24) = 1
  mem : ∀ x, x ≠ h.grand+24 → t.getMem x = s.getMem x

theorem Height.grandSpan (h : Height) : Span h.grand 64 := by cases h <;> unfold Span <;> decide

theorem Joined.advance {pos : Word} (r : Joined h q s t) (a : PairCall h q pos s)
    (f : Fork h s) :
    ∃ u, Steps image t 21 21 u ∧ u.pc = h.seek ∧
      u.getReg .x4 = h.grand ∧ OuterStep h t u := by
  have code := h.site.shared
  have p : field t 20 = h.grand := by
    rw [field,r.node,word,r.inserted.mem _ (by cases h <;> decide)
      (by rw [a.frame]; cases h <;> decide) (by rw [r.dst]; cases h <;> decide)
      (by intro i hi; omega)]
    exact a.data.parent
  have step0 : t.getMem (h.grand+24) = 0 := by
    rw [r.inserted.mem _ (by cases h <;> decide) (by rw [a.frame]; cases h <;> decide)
      (by rw [r.dst]; cases h <;> decide) (by intro i hi; omega)]
    exact f.step
  obtain ⟨v,up,here,k,par,lft,rgt,step,bit,start⟩ := code.resume r.pc
    (by rw [r.node]; exact h.parentSpan) (by rw [p]; exact h.grandSpan)
    (by rw [r.node]; cases h <;> unfold Span <;> decide)
  have z : word t h.grand 24 = 0 := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,step0]; rfl
  rw [p] at par
  rw [r.node] at lft rgt start
  rw [p,z] at step bit
  have draw : first t h.parentPtr = h.parentRecord := by
    have eq : first s h.parentPtr = h.parentRecord := by rw [first_eq]; exact a.data.start
    have saved := r.inserted.startEq
    rw [TopHash.start,TopHash.start,r.node,a.frame] at saved
    exact saved.trans eq
  obtain ⟨b,test,scan,row⟩ := code.range here (by rw [rgt]; cases h <;> unfold Span <;> decide)
    (by rw [lft]; exact h.parentSpan)
  have lazy : batch v = false := by rw [batch,k.regs _ (by decide),r.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at scan
  have off : displacement v = 0#64 := by rw [displacement,step]; rfl
  have atDraw : b.getReg .x20 = h.parentRecord := by
    rw [row.drawPtr,current,off,BitVec.add_zero,startAt,lft,first,MachineState.getMem,k.mem]
    exact draw
  have stop : b.getReg .x22 = first t (h.parentPtr ^^^ 64) := by
    rw [row.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),limit,off,
      BitVec.add_zero,bit,show (side 0 <<< (5 : Nat)) = 0#64 from rfl,BitVec.add_zero,startAt,rgt,
      first,MachineState.getMem,k.mem]; rfl
  obtain ⟨c,load,here',next,node,idx,_,cur,_,_,lim⟩ := code.scan scan
    (by rw [atDraw]; cases h <;> unfold Span <;> decide)
  rw [row.frame,par] at node
  rw [row.step,step] at idx
  rw [row.cursor,start] at cur
  rw [stop] at lim
  obtain ⟨u,inc,back,write,_⟩ := code.exhausted_range (n := 0) here'
    (by rw [node]; exact h.grandSpan) (by intro i hi; omega)
    (by rw [slot,cur,lim,show BitVec.ofNat 64 (32*0) = 0#64 from rfl,BitVec.add_zero]
        exact Bool.eq_false_iff.mpr (by simp [BitVec.ult]))
  have keep := (k.trans row.toKept).trans next
  have addr : stateAddr c = h.grand+24 := by rw [stateAddr,node]
  have store := write.stored
  have old : c.getMem (h.grand+24) = 0 := (congrFun keep.mem _).trans step0
  rw [incWord,addr,idx,old] at store
  exact ⟨_,((up.trans test).trans load).trans inc,back,write.frame.trans node,
    keep.regs.trans write.regs (fun _ h => h) (fun _ h => h),store,
    fun x ne => (write.keep x (by rw [addr]; exact ne)).trans (congrFun keep.mem x)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner
