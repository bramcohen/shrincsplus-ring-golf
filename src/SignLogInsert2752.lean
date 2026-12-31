import SignLogEmpty2752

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

structure SiblingSaved (h : Hash) (l : Layer) (u y x : MachineState) : Prop
    extends SavedAt l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y x where
  node : x.getReg .x4 = siblingPtr l
  mode : x.getReg .x7 = 0
  parent : field x 20 = parentPtr l
  step : word x (parentPtr l) 24 = 1
  left : first x (addr (LowerFrames.cut l)) = headSlot l
  label : x.getMem (headSlot l + 24) = 0

theorem keep_left (save : SavedAt l (siblingPtr l) (rightSlot l) (secondAnswer l h u) y x)
    (d : Word) (hd : d.toNat < 32) : x.getMem (headSlot l + d) = y.getMem (headSlot l + d) := by
  have gap : (headSlot l).toNat + 32 ≤ (rightSlot l).toNat := first_gap l
  have lo := (head_span l).1
  have hi := (head_span l).2.1
  have bound : (headSlot l + d).toNat = (headSlot l).toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have below : (siblingPtr l).toNat < 0xc0000 := by cases l <;> decide
  exact save.mem _ (by intro eq; rw [eq] at bound; omega) (.inl (by omega))

theorem DrawnPair.insert (d : DrawnPair h l u s t z v y) :
    ∃ x k, Prefix image h (stop l) y x k ∧ TracePrefix h (stop l) y x k [] ∧
      k ≤ 23 ∧ SiblingSaved h l u y x ∧ LowerFrame y x := by
  obtain ⟨data,parent⟩ := d.vacant
  obtain ⟨x,k,_,quiet,bound,save⟩ := save_at (stores_new l) data
  obtain ⟨path,calls⟩ := quiet.sound h
  have frame := saved_frame save (by cases l <;> decide)
    ⟨le_trans (by decide : 0x710e0 ≤ 0xc0000) (right_span l).1,(right_span l).2.1⟩
  have node := (save.regs .x4 (by decide)).trans d.sibling.node
  have read (q : Word) (ne : q ≠ siblingPtr l) (lo : q.toNat < 0xc0000) :=
    save.mem q ne (.inl (lt_of_lt_of_le lo (right_span l).1))
  refine ⟨x,k,path,calls,bound,⟨save,node,(save.regs _ (by decide)).trans d.sibling.batch,?_,?_,?_,?_⟩,frame⟩
  · rw [field,node,word,read _ (by cases l <;> decide) (by cases l <;> decide)]
    rw [TopHash.parent,d.sibling.node] at parent
    exact parent
  · rw [word,read _ (by cases l <;> decide) (by cases l <;> decide)]
    exact d.sibling.step
  · rw [TopSeek.first,read _ (by cases l <;> decide) (by cases l <;> decide),
      d.sibling.frame.mem _ (by cases l <;> decide),d.next.mem _ (by cases l <;> decide)]
    exact d.saved.start
  · have lo := (head_span l).1
    have hi := (head_span l).2.1
    have b : (headSlot l + 24).toNat = (headSlot l).toNat + 24 :=
      BitVec.toNat_add_of_lt (by change (headSlot l).toNat + 24 < 2^64; omega)
    refine (keep_left save _ (by decide)).trans ((d.sibling.frame.mem _ (.inr (by omega))).trans
      ((d.next.mem _ ?_).trans d.saved.flags))
    intro e
    have ne : (parentPtr l + 24).toNat < 0xc0000 := by cases l <;> decide
    rw [e] at b
    omega

end Alias29.U2752.SignerLog.Scan.PathWindow
