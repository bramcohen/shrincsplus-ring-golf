import HT3MatchedUse2752

/-! Derive the prerequisites of a new pair request at the first
unmatched pair reached by the repeated batch scan. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopCombine (loc)
open TopHash
open TopBatch (read w small Items)
open TopBatch.Next (Cursor Ready Trace Exit)
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {im : Image} {b : Word} {s t : MachineState} {g : TopBatch.Next.Layout}
variable {m n i j : Nat} {xs ys : Items}

/-- The frame's parent precedes this frame. Child pointers address
complete values above the request packet. A word at STOP also fits. -/
structure Available (g : TopBatch.Next.Layout) (s : MachineState) (n m : Nat) : Prop where
  table : Table s n m
  ports : Ports s
  before : (parent s).toNat + 64 ≤ g.f
  left : ∀ i < g.m, Span (w (read s (g.row i))) 16
  right : ∀ j < g.n, Span (w (read s (g.col j))) 16
  room : g.d+4*g.cap+4 ≤ 2^24

private theorem field (keep : TopBatch.Next.Frame g s t) (p : Word) (al : p.toNat%8 = 0)
    (off : Nat) (ok : TopBatch.Valid (p.toNat + off)) (lo : p.toNat + off < g.f+52)
    (sep : g.f+52 ≤ g.d) : TopSeek.word t p off = TopSeek.word s p off := by
  have addr : p + BitVec.ofNat 64 off = w (p.toNat+off) := by
    simp [w, BitVec.ofNat_add]
  have eq := keep _ ok (by omega) (.inl (by omega))
  rw [TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 al,addr]
  exact congrArg (BitVec.zeroExtend 64) (BitVec.eq_of_toNat_eq eq)

theorem Available.transfer (h : Available g s n m) (a : Ready g s xs) (d : Ready g t ys)
    (keep : TopBatch.Next.Frame g s t) : Table t n m := by
  have base := h.table
  obtain ⟨_,align,fk⟩ := g.frame
  have ka := g.children.2
  have ad := g.slots.2
  have hi := g.array.2
  have sep : g.f+52 ≤ g.d := by omega
  have same : t.getReg .x4 = s.getReg .x4 := d.ctl.frame.trans a.ctl.frame.symm
  have pos : (s.getReg .x4).toNat = g.f := by rw [a.ctl.frame,small (by omega)]
  have al := base.space.nodeFrame.align
  have words (off : Nat) (ok : off%4=0) (lo : off ≤ 20) :=
    field keep _ al off ⟨by omega,by omega⟩ (by omega) sep
  have startEq : start t = start s := by
    have eq := words 0 (by decide) (by decide)
    rw [TopSeek.word,TopSeek.word,
      show alignToDword (BitVec.ofNat 64 0) = 0#64 by decide,BitVec.add_zero] at eq
    rw [start,start,same]; exact eq
  have endEq : slot t = slot s := by
    have eq := words 4 (by decide) (by decide)
    rw [TopSeek.word,TopSeek.word,
      show alignToDword (BitVec.ofNat 64 4) = 0#64 by decide,BitVec.add_zero] at eq
    rw [slot,slot,same]; exact eq
  have par : parent t = parent s := by
    rw [parent,parent,same]; exact words 20 (by decide) (by decide)
  have modEq : modulus t = modulus s := by
    have before := h.before
    have ap := base.space.parentFrame.align
    rw [modulus,modulus,par]
    exact field keep _ ap 12 ⟨by omega,by omega⟩ (by omega) sep
  refine ⟨?_,by rw [same,startEq]; exact base.before,by rw [startEq]; exact base.aligned,
    by rw [startEq,endEq]; exact base.count,base.fit,modEq.trans base.modEq⟩
  constructor <;> simp only [same,par,endEq]
  exacts [base.space.nodeFrame,base.space.parentFrame,base.space.dest,base.space.nodeBefore,
    base.space.parentBefore]

theorem Available.pair (h : Available g s n m) (regs : RegsPreserved TopBatch.Next.writes s t)
    (keep : TopBatch.Next.Frame g s t) (d : Ready g t ys) (table : Table t n m)
    (hi : i < g.m) (hj : j < g.n) (l : t.getReg .x17 = w (read t (g.row i)))
    (r : t.getReg .x18 = w (read t (g.col j))) : PairReady t := by
  have p := h.ports
  have ports : Ports t :=
    ⟨(regs _ (by decide)).trans p.mode,(regs _ (by decide)).trans p.src,
      (regs _ (by decide)).trans p.bytes,(regs _ (by decide)).trans p.dst,
      (regs _ (by decide)).trans p.radix⟩
  have fk := g.frame.2.2
  have ka := g.children.2
  have ad := g.slots.2
  refine ⟨ports,d.ctl.ne,table.space.nodeFrame,?_,?_⟩
  · obtain ⟨al,lo,max⟩ := g.left
    rw [l,TopBatch.Next.Layout.row,keep _ ⟨by omega,by omega⟩ (by omega) (by omega)]
    exact h.left i hi
  · obtain ⟨al,lo,max⟩ := g.right
    rw [r,TopBatch.Next.Layout.col,keep _ ⟨by omega,by omega⟩ (by omega) (by omega)]
    exact h.right j hj

theorem Available.writable (h : Available g s n m) (d : Ready g t ys) : TopCombine.Room t := by
  have room := h.room
  have len := d.size
  have al := g.array.1
  have fk := g.frame.2.2
  have ka := g.children.2
  have ad := g.slots.2
  refine ⟨d.ctl.frameSpan,?_,?_⟩
  · rw [d.position,TopBatch.Next.Layout.pos,TopCombine.span,small (by omega),MEMORY_BYTES]
    constructor <;> omega
  · rw [d.position,d.ctl.frame,TopBatch.Next.Layout.pos,small (by omega),small (by omega)]; omega

/-- The concrete repeated scan either returns after filtering or makes
one request at the first new pair and appends its record through use. -/
theorem next (c : Blocks im b) (pc : s.pc = loc b 324)
    (cur : Cursor g s xs i j) (h : Available g s n m) :
    ∃ u ys k, Steps im s k k u ∧ k ≤ (7*g.r+16)*TopBatch.Next.turns g i j + (8*g.cap+10) ∧
      Trace im b g s xs i j u ys k ∧ Exit b g u ys ∧
      ((u.pc = loc b 240 ∧ Table u n m ∧ PairReady u ∧
        SimRun im s (hQuery (packet (pairWords u))) (k + (43+(7*n+8)+writeCost u))
          (fun t a cost => Appended b u t a n m ∧
            ∃ q ≤ 7*n+8, cost = ⟨k+(43+q+writeCost u),k+(190+q+writeCost u),1,1⟩)) ∨
       (u.pc = (if w (g.f-64) = u.getReg .x6 then loc b 318 else TopBatch.seek (loc b 300)) ∧
        TopBatch.Output u g.d (TopBatch.survivors ys))) := by
  obtain ⟨u,ys,k,steps,bound,_,_,regs,keep,trace,exit⟩ := TopBatch.Next.run c.batch pc cur
  refine ⟨u,ys,k,steps,bound,trace,exit,?_⟩
  rcases exit with ⟨here,d,i,hi,j,hj,l,r⟩ | ⟨here,_,_,_,data⟩
  · have table := h.transfer cur.ready d keep
    have pair := h.pair regs keep d table hi hj l r
    have sim := batch c here pair table d.ctl.mode (h.writable d)
    refine .inl ⟨here,table,pair,(SimRun.steps_then steps sim).conseq le_rfl ?_⟩
    rintro t a cost ⟨_,⟨out,q,le,rfl⟩,_,rfl⟩ _
    exact ⟨out,q,le,rfl⟩
  · exact .inr ⟨here,data⟩

#print axioms Available.transfer
#print axioms next
end Alias29.U2752.HT3.Matched
