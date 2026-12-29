import SignLogCapJunction2752
import SignLogHeadSeek2752
import TopSeekRows

/-! See docs/reduction/SignLogCapReload2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {z : Site} {s t : MachineState} {i n : Nat} {r : Result}

def seek (z : Site) := z.callPC - 152

private def front : Site → List (BitVec 32)
  | .lower .ht0 => TopSeek.code.take 33
  | .lower _ => middleCode.take 33
  | .owner _ => ownerCode.take 33

private def block (z : Site) := slice z.seek (front z)

private theorem installed (z : Site) : CodeAt image z.seek (front z) := by
  cases z with
  | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem free (z : Site) (u : MachineState) (lo : z.seek.toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < z.seek.toNat + 4 * (front z).length) : ¬ z.cut u := by
  have band := And.intro lo hi
  cases z with
  | lower l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  | owner l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)

private theorem runAt (z : Site) (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 33)
    (same : ∀ a, ((front a).drop i).take n = part i n)
    (pc : s.pc = loc z.seek i) (valid : r.obligs s) :
    Steps (block z) s r.steps r.cycles (out z.seek i r s) := by
  have c : CodeAt (block z) z.seek (front z) := by
    apply slice_at <;> cases z with
    | lower l => cases l <;> decide
    | owner l => cases l <;> decide
  have len : (front z).length = 33 := by
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  have sub : CodeAt (block z) (loc z.seek i) (part i n) := by
    rw [← same z]
    exact CodeAt.sub c i n (by omega)
  exact symRun_reloc run indep sub s pc valid

private theorem first (z : Site) (pc : s.pc = z.seek)
    (rootEq : s.getReg .x4 = s.getReg .x6)
    (span : Span (s.getReg .x4) 64) (cur : TopSeek.field s 28 ≠ 0) :
    ∃ t, Steps (block z) s 10 10 t ∧ t.pc = loc z.seek 24 ∧ Children s t := by
  let a := out z.seek 0 rootTest.res s
  have lead : Steps (block z) s 1 1 a := runAt z rootTest rfl (by decide)
    (by intro b; cases b with
        | lower l => cases l <;> rfl
        | owner l => cases l <;> rfl)
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have here : a.pc = loc z.seek (if root s then 6 else 1) :=
    TopSeek.branch 0x1018 0x1004 rfl (by decide) (by decide)
  have same : root s = true := by rw [root,rootEq,beq_self_eq_true]
  rw [if_pos same] at here
  let b := out z.seek 6 children.res a
  have run : Steps (block z) a 9 9 b := runAt z children rfl (by decide)
    (by intro v; cases v with
        | lower l => cases l <;> rfl
        | owner l => cases l <;> rfl) here (by
    simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 28 (by decide) (by decide),span.load 16 (by decide) (by decide),
      span.1,span.load 24 (by decide) (by decide)⟩)
  have dest : b.pc = loc z.seek (if TopSeek.live a then 24 else 15) :=
    TopSeek.branch 0x1048 0x1024 rfl (by decide) (by decide)
  have active : TopSeek.live s = true := bne_iff_ne.mpr cur
  have also : TopSeek.live a = true := active
  rw [if_pos also] at dest
  have keep : Kept s a := kept rfl rfl
  exact ⟨b,lead.trans run,dest,keep.trans (kept rfl rfl),
    by rw [if_pos (by simp [active])]; rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem range_run (z : Site) (pc : s.pc = loc z.seek 24)
    (lazy : s.getReg .x7 = 0) (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    ∃ t, Steps (block z) s 9 9 t ∧ t.pc = z.callPC ∧ Range s t := by
  let a := out z.seek 24 starts.res s
  have run : Steps (block z) s 9 9 a := runAt z starts rfl (by decide)
    (by intro v; cases v with
        | lower l => cases l <;> rfl
        | owner l => cases l <;> rfl) pc (by
    simp only [Result.obligs, starts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨p.1,p.load 0 (by decide) (by decide),d.1,d.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc z.seek (if s.getReg .x7 == 0 then 38 else 33) :=
    TopSeek.branch 0x1038 0x1024 rfl (by decide) (by decide)
  rw [if_pos (beq_iff_eq.mpr lazy)] at ap
  refine ⟨a,run,?_,⟨kept rfl rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  · rw [ap]
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  · simp only [clipped,batch,lazy,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,if_false]
    rfl

structure Reload (s t : MachineState) : Prop extends Kept s t where
  node : t.getReg .x4 = s.getReg .x4
  opposite : t.getReg .x8 = other s
  active : t.getReg .x9 = draw s
  index : t.getReg .x13 = TopSeek.field s 24
  bit : t.getReg .x14 = side (TopSeek.field s 24)
  current : t.getReg .x20 = TopSeek.first s (draw s) + ((TopSeek.field s 24 >>> (1 : Nat)) <<< (5 : Nat))

theorem reload (h : Hash) (pc : s.pc = z.seek) (rootEq : s.getReg .x4 = s.getReg .x6)
    (span : Span (s.getReg .x4) 64) (cur : TopSeek.field s 28 ≠ 0) (lazy : s.getReg .x7 = 0)
    (partner : Span (other s) 64) (source : Span (draw s) 64) :
    ∃ t, Prefix image h z.cut s t 19 ∧ t.pc = z.callPC ∧ Reload s t := by
  obtain ⟨a,lead,mid,kids⟩ := first z pc rootEq span cur
  have mode := (kids.regs .x7 (by decide)).trans lazy
  obtain ⟨t,run,atCall,row⟩ := range_run z mid mode
    (by rw [kids.partner]; exact partner) (by rw [kids.drawn]; exact source)
  have active : TopSeek.live s = true := bne_iff_ne.mpr cur
  refine ⟨t,((slice_run (installed z) (free z) (lead.trans run)).2.sound h).1,
    atCall,kids.toKept.trans row.toRow.toKept,?_,row.other.trans kids.partner,
    row.draw.trans kids.drawn,row.step.trans kids.step,row.side.trans kids.bit,?_⟩
  · rw [row.frame,kids.frame,if_pos (by simp [active])]
  · rw [row.drawPtr,current,startAt,displacement,kids.drawn,kids.step]
    simp only [TopSeek.first,MachineState.getMem,kids.mem]


def raised (s : MachineState) := s.setReg .x4 (TopSeek.field s 20)

theorem fresh (h : Hash) (pc : s.pc = loc z.seek 18)
    (child : Span (s.getReg .x4) 64) (par : Span (TopSeek.field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) (lazy : s.getReg .x7 = 0)
    (drawn : s.getReg .x4 = draw (raised s))
    (opposite : s.getReg .x4 ^^^ 64 = other (raised s)) :
    ∃ t, Prefix image h z.cut s t 15 ∧ t.pc = z.callPC ∧ Reload (raised s) t := by
  let a := out z.seek 18 TopSeek.parent.res s
  have lead : Steps (block z) s 6 6 a := runAt z TopSeek.parent rfl (by decide)
    (by intro v; cases v with
        | lower l => cases l <;> rfl
        | owner l => cases l <;> rfl) pc (by
    simp only [Result.obligs, TopSeek.parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨sibling.1,sibling.load 0 (by decide) (by decide),
      par.1,par.load 24 (by decide) (by decide),child.1,child.load 20 (by decide) (by decide)⟩)
  have mid : a.pc = loc z.seek 24 := TopSeek.dest (x := 0x1018) rfl (by decide)
  have pre : Kept (raised s) s := by
    refine ⟨?_,rfl⟩
    intro reg hr
    cases reg <;> first | rfl | exact absurd hr (by decide)
  have keep : Kept s a := kept rfl rfl
  have old := pre.trans keep
  have node : a.getReg .x4 = (raised s).getReg .x4 := rfl
  have drawEq : a.getReg .x9 = draw (raised s) := drawn
  have otherEq : a.getReg .x8 = other (raised s) := opposite
  have stepEq : a.getReg .x13 = TopSeek.field (raised s) 24 := rfl
  have sideEq : a.getReg .x14 = side (TopSeek.field (raised s) 24) := rfl
  obtain ⟨t,run,atCall,row⟩ := range_run z mid ((keep.regs .x7 (by decide)).trans lazy)
    sibling child
  refine ⟨t,((slice_run (installed z) (free z) (lead.trans run)).2.sound h).1,
    atCall,old.trans row.toRow.toKept,row.frame.trans node,row.other.trans otherEq,
    row.draw.trans drawEq,row.step.trans stepEq,row.side.trans sideEq,?_⟩
  rw [row.drawPtr,current,startAt,displacement,drawEq,stepEq]
  simp only [TopSeek.first,MachineState.getMem,old.mem]

end Alias29.U2752.LogHeads.Bucket.Site
