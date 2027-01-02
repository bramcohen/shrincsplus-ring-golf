import SignOwnerSeek
import SignOwnerFrameRows

/-! From a newly allocated owner heap, follow the zero step and
cursor on the first frame of every level. No labels are loaded and
memory does not change before the tip. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (Kept Span loc)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Height.firstFrame : Height → Nat
  | .four => 0x101400 | .five => 0x101800 | .six => 0x102000

def Height.firstList : Height → Nat
  | .four => 0x3a1450 | .five => 0x3ced50 | .six => 0x3fa250

def Height.tip : Height → Word
  | .four => 0x789c | .five => 0x8080 | .six => 0x88e4

theorem Height.site (h : Height) : OwnerSeek.Site h.seek := by
  cases h
  · exact .four
  · exact .five
  · exact .six

def extend (a : Word) : Word := (a.truncate 32).zeroExtend 64

def Space (i : Nat) (a : Word) (c : Nat) : Prop :=
  Span (framePtr i) 64 ∧ framePtr i ≠ 0x101040 ∧
  (extend a).ult (extend (a + atByte (32*c))) = true

/-- Check pointer arithmetic independently of the machine states. -/
inductive Route (f b : Nat) : List Nat → Nat → Word → Nat → Prop
  | tip {i c : Nat} {a : Word} (room : Space i a c)
      (ptr : framePtr i = atByte f) (beginAt : (a.truncate 32).toNat = b) : Route f b [c] i a 0
  | inner {i c d n : Nat} {cs : List Nat} {a : Word} (room : Space i a c)
      (left : extend (child i false) = framePtr (2*i)) (active : framePtr (2*i) ≠ 0)
      (more : Route f b (d::cs) (2*i) (rowEnd a c i) n) : Route f b (c::d::cs) i a (n+1)

theorem Height.route (h : Height) :
    Route h.firstFrame h.firstList (capacity h).tail 2 0x104000 (h.value.toNat-1) := by
  cases h
  · change Route 0x101400 0x3a1450 [9667,2319,1183,616] 2 0x104000 3
    repeat' first | apply Route.inner | apply Route.tip | exact ⟨by unfold Span; decide,by decide,by decide⟩ | decide
  · change Route 0x101800 0x3ced50 [9667,2319,1183,162,274] 2 0x104000 4
    repeat' first | apply Route.inner | apply Route.tip | exact ⟨by unfold Span; decide,by decide,by decide⟩ | decide
  · change Route 0x102000 0x3fa250 [9667,2319,1183,162,77,211] 2 0x104000 5
    repeat' first | apply Route.inner | apply Route.tip | exact ⟨by unfold Span; decide,by decide,by decide⟩ | decide

variable {s t : MachineState} {i c f b n : Nat} {a d : Word} {p : Word} {leaf : Bool}

theorem Face.fresh (face : Face i leaf a d 0 s) (span : Span (framePtr i) 64) :
    s.getWord32 (framePtr i+16) = (child i leaf).truncate 32 ∧
    s.getWord32 (framePtr i+24) = 0 ∧ s.getWord32 (framePtr i+28) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [getWord32_eq,(aligned_add _ 16 span.1).1,(aligned_add _ 16 span.1).2]
    exact face.left
  · rw [getWord32_eq,(aligned_add _ 24 span.1).1,(aligned_add _ 24 span.1).2,
      show alignToDword 24 = 24#64 from rfl,face.step]
    rfl
  · rw [getWord32_eq,(aligned_add _ 28 span.1).1,(aligned_add _ 28 span.1).2,
      show alignToDword 28 = 24#64 from rfl,face.step]
    rfl

private theorem seek (site : OwnerSeek.Site p) (pc : s.pc = p)
    (node : s.getReg .x4 = framePtr i) (root : s.getReg .x6 = 0x101040)
    (face : Face i leaf a (atByte (32*c)) 0 s) (room : Space i a c)
    (active : leaf = false → extend (child i leaf) ≠ 0) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc p (if leaf then 65 else 6) ∧
      t.getReg .x4 = framePtr i ∧ Kept s t := by
  obtain ⟨span,ne,less⟩ := room
  obtain ⟨t,go,here,ptr,keep⟩ := site.seek pc (by rw [node]; exact span)
  have notRoot : TopSeek.root s = false := by
    rw [TopSeek.root,node,root]; exact beq_eq_false_iff_ne.mpr ne
  have en : TopSeek.field s 4 = extend a := by
    rw [TopSeek.field,node]
    exact congrArg (BitVec.zeroExtend 64) face.finish
  have lim : TopSeek.field s 8 = extend (a+atByte (32*c)) := by
    rw [TopSeek.field,node]
    exact congrArg (BitVec.zeroExtend 64) face.limit
  have notFull : TopSeek.full s = false := by rw [TopSeek.full,en,lim,less]; rfl
  have left : TopSeek.field s 16 = extend (child i leaf) := by
    rw [TopSeek.field,node]
    exact congrArg (BitVec.zeroExtend 64) face.left
  have tip : TopSeek.tip s = leaf := by
    rw [TopSeek.tip,left]
    cases leaf
    · exact beq_eq_false_iff_ne.mpr (active rfl)
    · rfl
  simp only [TopSeek.seekCost,OwnerSeek.seekPC,notRoot,notFull,tip,Bool.false_eq_true,if_false] at go here
  exact ⟨t,go,here,ptr.trans node,keep⟩

structure Empty (f b : Nat) (s : MachineState) : Prop where
  ptr : s.getReg .x4 = atByte f
  start : (s.getWord32 (atByte f)).toNat = b
  finish : (s.getWord32 (atByte (f+4))).toNat = b
  number : (s.getWord32 (atByte (f+40))).toNat = 0

private theorem leafData (face : Face i true a d 0 s) (span : Span (framePtr i) 64)
    (ptr : s.getReg .x4 = framePtr i) (frame : framePtr i = atByte f)
    (beginAt : (a.truncate 32).toNat = b) : Empty f b s := by
  have read (k : Nat) : s.getWord32 (atByte (f+k)) =
      rd s i (alignToDword (atByte k)) (byteOffset (atByte k) / 4) := by
    have eq : atByte (f+k) = framePtr i + atByte k := by rw [frame,atByte,atByte,atByte,BitVec.ofNat_add]
    rw [eq,getWord32_eq,(aligned_add _ _ span.1).1,(aligned_add _ _ span.1).2]; rfl
  refine ⟨ptr.trans frame,?_,?_,?_⟩
  · have e : s.getWord32 (atByte f) = a.truncate 32 := (read 0).trans face.start
    rw [e,beginAt]
  · have e : s.getWord32 (atByte (f+4)) = a.truncate 32 := (read 4).trans face.finish
    rw [e,beginAt]
  · have e : s.getWord32 (atByte (f+40)) = 0 := (read 40).trans (face.number rfl)
    rw [e]; rfl

theorem Route.walk {cs : List Nat} (route : Route f b cs i a n) (site : OwnerSeek.Site p)
    (pc : s.pc = p) (ptr : s.getReg .x4 = framePtr i) (root : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (frames : Firsts cs i a s) :
    ∃ t, Steps image s (18*n+6) (18*n+6) t ∧ t.pc = loc p 65 ∧ Empty f b t ∧ Kept s t := by
  induction route generalizing s with
  | tip room frame beginAt =>
    have faces := frames
    rw [Firsts] at faces
    obtain ⟨t,go,here,ptr',keep⟩ := seek site pc ptr root faces.1 room (by simp)
    have first := frames.keep keep.mem
    rw [Firsts] at first
    exact ⟨_,go,here,leafData first.1 room.1 ptr' frame beginAt,keep⟩
  | @inner i c d n cs a room left active more ih =>
    have faces := frames
    rw [Firsts] at faces
    obtain ⟨u,front,here,ptr',keep⟩ := seek site pc ptr root faces.1 room (fun _ eq => active (left.symm.trans eq))
    have all := frames.keep keep.mem
    rw [Firsts] at all
    obtain ⟨link,step,cur⟩ := all.1.fresh room.1
    obtain ⟨v,join,next,ptr'',after⟩ := site.shared.first_child here ptr'
      ((keep.regs _ (by decide)).trans mode) room.1 link step cur
    have k := keep.trans after
    obtain ⟨t,run,last,tip,rest⟩ := ih next (ptr''.trans left)
      ((k.regs _ (by decide)).trans root) ((k.regs _ (by decide)).trans mode)
      (all.2.keep after.mem)
    have cost : 6+12+(18*n+6) = 18*(n+1)+6 := by omega
    exact ⟨_,((front.trans join).trans run).of_eq cost cost,last,tip,k.trans rest⟩

structure AtTip (h : Height) (t : MachineState) : Prop where
  pc : t.pc = h.tip
  ctrl : t.getReg .x3 = 0x100000
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = framePtr (2^h.value.toNat * 2 - 1)
  port : ports t = (0,0x2000,64,0x2040)
  empty : Empty h.firstFrame h.firstList t

def Height.descent (h : Height) := 18 * h.value.toNat + 1

theorem Seeking.first_tip {h : Height} (initial : Seeking h s) (inst : Installed h s) :
    ∃ t, Steps image s h.descent h.descent t ∧ AtTip h t ∧ Kept s t := by
  obtain ⟨port,faces⟩ := inst.firsts
  have first : Face 1 false 0x104000 0 0 s ∧ Firsts (capacity h).tail 2 0x104000 s := by
    cases h <;> exact faces
  obtain ⟨left,step,cur⟩ := first.1.fresh (by unfold Span; decide)
  obtain ⟨u,run,up,node,kept⟩ := h.site.initial_root initial.pc initial.node initial.root
    initial.pass left step cur
  obtain ⟨t,rest,tp,empty,after⟩ := h.route.walk h.site up node
    ((kept.regs _ (by decide)).trans initial.root) ((kept.regs _ (by decide)).trans initial.pass)
    (first.2.keep kept.mem)
  have same := kept.trans after
  have cost : 13 + (18*(h.value.toNat-1)+6) = h.descent := by cases h <;> rfl
  refine ⟨_,(run.trans rest).of_eq cost cost,⟨tp.trans (by cases h <;> rfl),
    (same.regs _ (by decide)).trans initial.ctrl,(same.regs _ (by decide)).trans initial.root,
    (same.regs _ (by decide)).trans initial.pass,(same.regs _ (by decide)).trans initial.twin,
    (same.regs _ (by decide)).trans initial.radix,(same.regs _ (by decide)).trans initial.last,
    ?_,empty⟩,same⟩
  rw [ports,same.regs _ (by decide),same.regs _ (by decide),same.regs _ (by decide),
    same.regs _ (by decide)]
  exact port

end Alias29.U2752.Signer.Scan.Stores.Owner
