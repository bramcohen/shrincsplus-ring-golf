import VerifierAbsorbState

/-! Memory outside the caller's endpoint interval is stable except
for the HASH workspace and the three mutable words of a pair. The
same control words are also stable across the later pair writers. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

variable {s u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {j k m : Nat} {i : Fin 9} {tree : Nat} {ys : Ends}

def Records (u z : MachineState) := ∀ p : Word, 8192 ≤ p.toNat →
  p.toNat < 13824 ∨ 14544 ≤ p.toNat → z.getMem p = u.getMem p

theorem markRange : ∀ (l : Fin 4) (i : Fin 9) (d : Nat), d ∈ [0,8,16] →
    let q := markPtr l i + BitVec.ofNat 64 d
    8192 ≤ q.toNat ∧ q.toNat < 13824 := by
  intro l i d hd
  simp at hd
  obtain ⟨_,_,lo,hi,_⟩ := locations l i
  dsimp only
  rw [BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Marks.keep (h : Marks s u l) (mem : Records u z) : Marks s z l := by
  intro i
  have keep (d : Nat) (hd : d ∈ [0,8,16]) :=
    mem (markPtr l i + BitVec.ofNat 64 d) (markRange l i d hd).1 (.inl (markRange l i d hd).2)
  have low := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at low
  have mid : z.getMem (markPtr l i + 8) = _ := keep 8 (by decide)
  have top : z.getMem (markPtr l i + 16) = _ := keep 16 (by decide)
  dsimp only
  rw [low,mid,top]
  exact h i

theorem Control.keep (h : Control s u l v) (mem : Records u z)
    (regs : ∀ r ∈ [Reg.x1,.x4,.x26,.x27], z.getReg r = u.getReg r) : Control s z l v := by
  refine ⟨(regs _ (by decide)).trans h.layerWord,(regs _ (by decide)).trans h.ptr,
    (regs _ (by decide)).trans h.leaf,(regs _ (by decide)).trans h.tree,h.bound,
    ?_,?_,h.valid,h.marks.keep mem,?_⟩
  · apply h.data.keep
    intro q lo _
    unfold rows base at lo
    exact mem q (by omega) (by omega)
  · apply h.selectors.keep
    intro q lo _ _
    exact mem q (by omega) (by omega)
  · intro d
    have low := (locations l d).2.2.2.2
    exact (mem _ (by omega) (by omega)).trans (h.word d)

theorem Frame.records (a : Frame u z l j k) (hi : k ≤ 9) : Records u z := by
  intro q lo range
  have := index_le l hi
  exact a.mem q (.outside (by omega) range) (by omega)

theorem Frame.trans (a : Frame u w l j k) (b : Frame w z l k m) (lo : j ≤ k) (hi : k ≤ m) :
    Frame u z l j m := by
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h),?_⟩
  intro q safe pos
  unfold index at pos
  exact (b.mem q safe (by unfold index; omega)).trans (a.mem q safe (by unfold index; omega))

theorem Frame.pairs (a : Frame u z l j k) (hi : k ≤ 9) (h : Prefix u tree ys l i) :
    Prefix z tree ys l i := by
  intro b hb d hd
  have small := hb.trans_le (PairWrite.active l i).1
  have off : d ≤ 64 := by simp [PairWrite.fixed] at hd; omega
  have := index_le l hi
  apply (a.mem _ (.fixed small hd) _).trans (h b hb d hd)
  rw [dst,bv_ofNat_toNat_of_lt (by omega)]
  omega

def put (ys : Ends) (j : Nat) (y : Node) : Ends := fun k => if k = j then y else ys k

theorem prior (h : Prefix z tree ys l i) (old : PairWrite.need l i ≤ k) (y : Node) :
    Prefix z tree (put ys k y) l i := by
  intro b hb
  have len := (PairWrite.used_mono (PairWrite.oddRow l) (show b+1 ≤ PairWrite.slots l i from hb))
  rw [← PairWrite.used_next,(PairWrite.active l i).2.2.1] at len
  have ready := h b hb
  unfold PairWrite.Filled PairWrite.right at ready ⊢
  unfold PairWrite.takeCount at len
  split_ifs at len ready ⊢ <;> simp only [put,if_neg (by omega : PairWrite.used (PairWrite.oddRow l) b ≠ k)]
  · exact ready
  · rw [if_neg (by omega)]
    exact ready

end Alias29.U2752.Verifier.Absorb
