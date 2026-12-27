import SignRouteTipInsert

/-! The first matched parent of each lower tree. Both child records
and the original leaf exports are still readable at the branch. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m : MachineState} {h : Hash}
open Alias29.U2752.HT3.Matched (Table)
open LowerLeaf.All (Available)

structure PairEntry (h : Hash) (l : Layer) (u y x m : MachineState) : Prop where
  saved : SiblingSaved h l u y x
  pc : m.pc = loc (seekPC l) (matched l)
  ordered : TopSeek.AfterOne (parentPtr l) (headSlot l) (rightSlot l) x m

theorem TwoTips.pair (d : TwoTips h l r u s t z v y) :
    ∃ x m k, Steps image y k (k+15) m ∧ k ≤ 48 ∧ PairEntry h l u y x m := by
  obtain ⟨x,k,store,bound,save⟩ := d.insert
  obtain ⟨m,run,pc,out⟩ := save.match_pair
  exact ⟨x,m,k+25,by rw [show k+25+15 = k+15+25 by omega]; exact store.trans run,
    by omega,save,pc,out⟩

theorem PairEntry.mem (a : PairEntry h l u y x m) (q : Word)
    (par : q ≠ parentPtr l + 24) (node : q ≠ siblingPtr l)
    (gap : q.toNat < (rightSlot l).toNat ∨ (rightSlot l).toNat + 32 ≤ q.toNat) :
    m.getMem q = y.getMem q := (a.ordered.keep q par).trans (a.saved.mem q node gap)

theorem PairEntry.fixed (a : PairEntry h l u y x m) (q : Word)
    (safe : q.toNat < 0x92000 ∨ (0xb2000 ≤ q.toNat ∧ q.toNat < 0xc0000) ∨
      0x800000 ≤ q.toNat) : m.getMem q = y.getMem q := by
  obtain ⟨lo,hi,_⟩ := right_span l
  refine a.mem _ ?_ ?_ (by omega)
  all_goals rintro rfl; cases l <;> exact absurd safe (by decide)

theorem PairEntry.transfer (a : PairEntry h l u y x m) : Transfer y m := by
  refine ⟨(a.ordered.regs _ (by decide)).trans (a.saved.regs _ (by decide)),
    a.fixed _ (by decide),a.fixed _ (by decide),?_⟩
  intro q safe
  unfold Safe at safe
  exact a.fixed _ (by omega)

theorem PairEntry.available (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    Available l u m := by
  constructor
  · intro f hf j hj
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    refine (a.fixed _ (.inl ?_)).trans (d.available.triple f hf j hj)
    rw [LowerLeaf.All.triple_addr (by omega) hj]
    omega
  · intro q lo hi
    have bound : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (a.fixed _ (.inr (.inr (bound.trans lo)))).trans (d.available.marks q lo hi)

/-- Both stored labels and both link words are zero. The payloads
come from the two distinct reduced replies. -/
def Payload (l : Layer) (m : MachineState) (p : Word) (a : BitVec 256) : Prop :=
  m.getMem p = a.extractLsb' 0 64 ∧ m.getMem (p + 8) = high l a ∧
    m.getMem (p + 16) = 0 ∧ m.getMem (p + 24) = 0

theorem PairEntry.records (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    Payload l m (headSlot l) (firstAnswer l h u) ∧
    Payload l m (rightSlot l) (secondAnswer l h u) := by
  have keep (q : Word) (lo : 0xc0000 ≤ q.toNat) (hi : q.toNat ≤ 0xfcf000)
      (off : Word) (ho : off.toNat < 32) : m.getMem (q + off) = x.getMem (q + off) := by
    apply a.ordered.keep
    intro eq
    have bound : (parentPtr l + 24).toNat < 0xc0000 := by cases l <;> decide
    rw [←eq,BitVec.toNat_add_of_lt (by omega)] at bound
    omega
  obtain ⟨ll,lh,_⟩ := head_span l
  obtain ⟨rl,rh,_⟩ := right_span l
  have left (off : Word) (ho : off.toNat < 32) :=
    (keep _ ll lh off ho).trans (keep_left a.saved.toSavedAt off ho)
  have right := keep _ rl (by omega)
  obtain ⟨lo,hi,links,flags⟩ := d.record
  refine ⟨⟨?_,(left _ (by decide)).trans hi,(left _ (by decide)).trans links,
    (left _ (by decide)).trans flags⟩,
    ?_,(right _ (by decide)).trans a.saved.hi,(right _ (by decide)).trans a.saved.links,
    (right _ (by decide)).trans a.saved.flags⟩
  · simpa using (left 0 (by decide)).trans (by simpa using lo :
      y.getMem (headSlot l + 0) = (firstAnswer l h u).extractLsb' 0 64)
  · simpa using (right 0 (by decide)).trans (by simpa using a.saved.lo :
      x.getMem (rightSlot l + 0) = (secondAnswer l h u).extractLsb' 0 64)

theorem PairEntry.ready (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    TopHash.PairReady m := by
  have reg (j : Reg) (hs : j ∉ TopSeek.scratch) (hk : j ∉ [.x8,.x9,.x16,.x19]) :=
    (a.ordered.regs j hs).trans (a.saved.regs j hk)
  have root : m.getReg .x6 = 0x92040 :=
    (reg _ (by decide) (by decide)).trans ((d.sibling.frame.regs _ (by decide)).trans
      ((d.next.regs _ (by decide)).trans ((d.saved.regs _ (by decide)).trans d.first.root)))
  refine ⟨⟨(reg _ (by decide) (by decide)).trans d.sibling.parsed.mode,
    (reg _ (by decide) (by decide)).trans d.sibling.parsed.src,
    (reg _ (by decide) (by decide)).trans d.sibling.parsed.len,
    (reg _ (by decide) (by decide)).trans d.sibling.parsed.dst,
    (reg _ (by decide) (by decide)).trans d.sibling.parsed.radix⟩,?_,?_,?_,?_⟩
  · rw [a.ordered.frame,root]; cases l <;> decide
  · rw [a.ordered.frame]; constructor <;> cases l <;> decide
  · obtain ⟨lo,hi,align⟩ := head_span l
    rw [a.ordered.left]
    exact ⟨by omega,le_trans (Nat.add_le_add_right hi 16) (by decide),align⟩
  · obtain ⟨lo,hi,align⟩ := right_span l
    rw [a.ordered.right]
    exact ⟨by omega,by unfold MEMORY_BYTES; omega,align⟩

def parentMod (l : Layer) : Nat := LowerFrames.choose l 16 1 8

theorem PairEntry.heap (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y)
    (q : Word) (lo : 0x92000 ≤ q.toNat) (hi : q.toNat < 0xc0000)
    (left : q ≠ addr (cut l)) (right : q ≠ siblingPtr l) (par : q ≠ parentPtr l + 24) :
    m.getMem q = s.getMem q :=
  (a.mem q par right (.inl (lt_of_lt_of_le hi (right_span l).1))).trans
    (d.heap q lo hi left par)

theorem PairEntry.empty (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    EmptyFrame l (cut l / 2) m := by
  apply emptyFrame d.init (by cases l <;> decide) (by cases l <;> decide)
    a.ordered.frame (by cases l <;> rfl)
  rintro _ (rfl|rfl|rfl) <;> apply a.heap d <;> cases l <;> decide

/-- The matched parent has an empty list. Its own parent supplies the
modulus used to label the next insertion. -/
theorem PairEntry.table (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    Table m 0 (parentMod l) := by
  have empty := a.empty d
  have eq := empty.start.trans empty.dest.symm
  refine ⟨empty.space,by rw [eq]; exact empty.space.nodeBefore,
    by rw [eq]; exact empty.space.dest.align,by rw [eq]; rfl,?_,empty.modulus.trans ?_⟩
  · unfold Uniform2752.JoinLabel.Fits
    cases l <;> decide
  · cases l <;> rfl

#print axioms TwoTips.pair
#print axioms PairEntry.available
#print axioms PairEntry.records
#print axioms PairEntry.ready
#print axioms PairEntry.empty
#print axioms PairEntry.table
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
