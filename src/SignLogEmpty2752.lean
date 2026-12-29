import SignLogSiblingDraw2752
import TopSeekOne

/-! See docs/reduction/SignLogTipDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (word first field loc)
open Tip (parentPtr siblingPtr firstAnswer secondAnswer SavedAt Vacant matched)
open LogHeap (lists)
variable {l : Layer} {s t u v z y x m : MachineState} {h : Hash}

structure DrawnPair (h : Hash) (l : Layer) (u s t z v y : MachineState) : Prop where
  init : LogHeap.First l u s
  first : Tip.Landed h l u s t
  saved : SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z
  next : Tip.Second l z v
  sibling : Tip.Sibling h l u v y

def rightSlot (l : Layer) := lists l (LowerFrames.cut l + 1)

theorem right_span (l : Layer) :
    0xc0000 ≤ (rightSlot l).toNat ∧ (rightSlot l).toNat + 32 ≤ 0xff6000 ∧
      (rightSlot l).toNat % 8 = 0 := by
  have span := LogHeap.list_span (l := l) (j := LowerFrames.cut l + 1) (by cases l <;> decide)
  exact ⟨span.1,le_trans (Nat.add_le_add_right span.2.1 32) (by decide),span.2.2⟩

theorem first_gap (l : Layer) : (headSlot l).toNat + 32 ≤ (rightSlot l).toNat := by
  have bound : LowerFrames.cut l < LowerFrames.count l := by cases l <;> decide
  have := LogHeap.cap_pos (by cases l <;> decide) bound
  rw [headSlot,rightSlot,LogHeap.list_step bound]
  omega

/-- The first insertion updated its own END and the parent's STEP.
The other frame words still come from the original installation. -/
theorem DrawnPair.heap (d : DrawnPair h l u s t z v y) (q : Word)
    (lo : 0x92000 ≤ q.toNat) (hi : q.toNat < 0xc0000)
    (node : q ≠ addr (LowerFrames.cut l)) (state : q ≠ parentPtr l + 24) :
    y.getMem q = s.getMem q :=
  (d.sibling.frame.mem _ (.inr (by omega))).trans ((d.next.mem _ state).trans
    ((d.saved.mem _ node (.inl (lt_of_lt_of_le hi (head_span l).1))).trans
      (d.first.mem _ (.inr (by omega)))))

/-- Reading START, END, the parent pointer and its modulus suffices
to certify the first destination in an installed node. -/
structure EmptyFrame (l : Layer) (j : Nat) (y : MachineState) : Prop where
  dest : TopHash.slot y = lists l j
  start : TopHash.start y = lists l j
  parent : TopHash.parent y = addr (j/2)
  modulus : TopHash.modulus y =
    ((LowerFrames.w (LogHeap.modulus l (j/2))).truncate 32).zeroExtend 64
  space : TopHash.Space y

theorem emptyFrame (init : LogHeap.First l u s) {j : Nat} (lo : 2 ≤ j) (hi : j < LowerFrames.count l)
    (ptr : y.getReg .x4 = addr j)
    (parentAddr : ((((LowerFrames.w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32).zeroExtend 64 =
      addr (j/2))
    (read : ∀ q, q = addr j ∨ q = addr j + 16 ∨ q = addr (j/2) + 8 → y.getMem q = s.getMem q) :
    EmptyFrame l j y := by
  have size := LowerFrames.count_le l
  have f := init.toReady.read j (by omega) hi
  have p := init.toReady.read (j/2) (by omega) (by omega)
  have rd := TopSeek.word_eq_getWord32 (p := addr j)
    (LowerFrames.aligned (by omega : j < 1984) rfl) s
  have rp := TopSeek.word_eq_getWord32 (p := addr (j/2))
    (LowerFrames.aligned (by omega : j/2 < 1984) rfl) s
  have par : TopHash.parent y = addr (j/2) := by
    rw [TopHash.parent,ptr,read _ (.inr (.inl rfl))]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) f.parent).trans ?_)
    exact parentAddr
  obtain ⟨lower,upper,aligned⟩ := LogHeap.list_span hi.le
  have narrow : ((lists l j).truncate 32).zeroExtend 64 = lists l j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  have dest : TopHash.slot y = lists l j := by
    rw [TopHash.slot,ptr,read _ (.inl rfl)]
    have eq := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) f.finish).trans narrow)
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  refine ⟨dest,?_,par,?_,?_⟩
  · rw [TopHash.start,ptr,read _ (.inl rfl)]
    have eq := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) f.start).trans narrow)
    rw [word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  · rw [TopHash.modulus,par,read _ (.inr (.inr rfl))]
    exact (rp 12).trans (congrArg (BitVec.zeroExtend 64) p.modulus)
  · have node (i : Nat) (bound : i < 1984) :
        TopHash.Span (addr i) 64 ∧ (addr i).toNat + 64 ≤ (lists l j).toNat := by
      have := LowerFrames.addr_nat bound.le
      unfold LowerFrames.base at this
      refine ⟨⟨by omega,?_,by omega⟩,by omega⟩
      unfold MEMORY_BYTES
      omega
    have a := node j (by omega)
    have b := node (j/2) (by omega)
    constructor
    · rw [ptr]; exact a.1
    · rw [par]; exact b.1
    · rw [dest]; exact ⟨by omega,le_trans (Nat.add_le_add_right upper 32) (by decide),aligned⟩
    · rw [ptr,dest]; exact a.2
    · rw [par,dest]; exact b.2

theorem DrawnPair.vacant (d : DrawnPair h l u s t z v y) :
    Vacant l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y ∧
    TopHash.parent y = parentPtr l := by
  have empty : EmptyFrame l (LowerFrames.cut l + 1) y := by
    apply emptyFrame d.init (by cases l <;> decide) (by cases l <;> decide) d.sibling.node (by cases l <;> rfl)
    rintro _ (rfl|rfl|rfl) <;> apply d.heap <;> cases l <;> decide
  refine ⟨⟨d.sibling.parsed,d.sibling.nonce,d.sibling.node,d.sibling.batch,
    empty.dest,empty.start,empty.modulus.trans ?_,empty.space⟩,empty.parent.trans ?_⟩
  all_goals cases l <;> rfl

end Alias29.U2752.SignerLog.Scan.PathWindow
