import SignLogHT3RecordSigner2752

/-! See docs/reduction/SignLogHT3RecordJoin2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open HT3Walk.Bank (Live Whole)
open SignerLog (sub image)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure Handoff (entry s : MachineState) (z : FrameFive.Sizes) : Prop where
  pc : s.pc = 0x5cb8
  installed : Grandchild.Installed s 0x1010
  header : FrameFive.Header s
  input : FrameFive.Input s z
  four : Resume.Ready .four s
  three : Resume.Ready .three s
  live : Live entry s 5
  whole : Whole s 5

variable {s : MachineState} {z : FrameFive.Sizes} {x : ShrincsGolf.Input sub.sizes .sign}
  {h : Hash} {b o : Nat}

theorem Handoff.root (v : Handoff (initialState sub .sign x) s z) (hash : Hash) :
    ∃ tree mark, FixedSegment image hash (LogCap.TopBack (initialState sub .sign x) tree mark)
      s (Resume.blocks z) (ordinary z) :=
  record_segment v.pc v.installed v.header v.input v.four v.three v.live v.whole hash

def Within (entry : MachineState) (b o : Nat) (s : MachineState) :=
  ∃ z, Handoff entry s z ∧ b + Resume.blocks z ≤ 609051 ∧ o + ordinary z ≤ 4408522852

theorem Handoff.within {entry : MachineState} (v : Handoff entry s z)
    (hb : b ≤ 575843) (ho : o ≤ 1099880017) : Within entry b o s := by
  obtain ⟨blocks,_,cost⟩ := allowance z
  exact ⟨z,v,by omega,by omega⟩

private theorem endpoint {im : Image} {post : MachineState → Prop}
    (run : FixedSegment im h post s b o) :
    FixedSegment im h (fun _ => False) s b o ∨
      ∃ t, post t ∧ FixedSegment im h (Eq t) s b o := by
  induction run with
  | next hp => exact .inr ⟨_,hp,.next rfl⟩
  | closed path => exact .inl (.closed path)
  | steps path _ ih =>
    rcases ih with done|⟨t,ok,tail⟩
    · exact .inl (.steps path done)
    · exact .inr ⟨t,ok,.steps path tail⟩
  | hash hf h0 hv _ ih =>
    rcases ih with done|⟨t,ok,tail⟩
    · exact .inl (.hash hf h0 hv done)
    · exact .inr ⟨t,ok,.hash hf h0 hv tail⟩
  | weaken _ hb ho ih =>
    rcases ih with done|⟨t,ok,tail⟩
    · exact .inl (done.weaken hb ho)
    · exact .inr ⟨t,ok,tail.weaken hb ho⟩

theorem joined (prefixRun : FixedSegment image h (Within (initialState sub .sign x) b o) s b o)
    (hb : b ≤ 609051) (ho : o ≤ 4408522852) :
    ∃ tree mark, FixedSegment image h (LogCap.TopBack (initialState sub .sign x) tree mark)
      s 609051 4408522852 := by
  rcases endpoint prefixRun with closed|⟨t,⟨z,v,blocks,cost⟩,path⟩
  · refine ⟨s,Root.mark s 0 0,?_⟩
    exact (closed.bind (b' := 0) (o' := 0) (fun _ no => no.elim)).weaken hb ho
  obtain ⟨tree,mark,tail⟩ := v.root h
  refine ⟨tree,mark,?_⟩
  refine FixedSegment.weaken (path.bind (b' := Resume.blocks z) (o' := ordinary z) ?_) blocks cost
  rintro _ rfl
  exact tail

theorem startup (prefixRun : FixedSegment image h (Within (initialState sub .sign x) b o)
    (Signer.Entry.treeState (initialState sub .sign x)) b o)
    (hb : b ≤ 609051) (ho : o ≤ 4408522852) :
    ∃ tree mark, FixedSegment image h (LogCap.Ready (initialState sub .sign x) tree h mark 0 0)
      (initialState sub .sign x) 609052 4408578386 := by
  obtain ⟨tree,mark,path⟩ := joined prefixRun hb ho
  exact ⟨tree,mark,LogCap.entry path⟩

#print axioms Handoff.root
#print axioms Handoff.within
#print axioms joined
#print axioms startup
end Alias29.U2752.SignerLog.HT3Return
