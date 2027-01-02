import SignHistoryAttached
import SignHT3Path

/-! From a paid coordinate selection to the HT2 entry in the signing image. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry Alias29.Images
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

theorem AttachedEntry.heap_frame (hit : AttachedEntry entry h s u n k a p)
    (x : Word) (lo : 0x50000 ≤ x.toNat) (up : x.toNat < 0x58000) :
    u.getMem x = s.getMem x := by
  have bd := And.intro lo up
  refine (hit.memory x ?_).trans ((reply_frame s a).mem x ?_)
  · refine ⟨?_,?_⟩
    · unfold Fields.Outside; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd bd (by decide)
  · refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd lo (by decide)

theorem AttachedEntry.heap (hit : AttachedEntry entry h s u n k a p)
    (heap : HT3.Children s) : HT3.Children u := by
  intro i hi lt
  rw [hit.heap_frame _ ?_ ?_]
  · exact heap i hi lt
  all_goals
    rw [HT3.ptr, HT3.word, BitVec.toNat_add, BitVec.toNat_ofNat, show (16 : Word).toNat = 16 by rfl]
    omega

theorem HT3.Table.of_high (table : HT3.Table s)
    (keep : ∀ x : Word, 0xffb360 ≤ x.toNat → x.toNat < 0xffb370 → t.getMem x = s.getMem x) :
    HT3.Table t := by
  intro i hi
  have eq : HT3.modAt t i = HT3.modAt s i := by
    unfold HT3.modAt MachineState.getHalfword
    rw [keep] <;> rw [alignToDword_toNat,HT3.tab_nat hi] <;> omega
  rw [eq]
  exact table i hi

theorem Live.to_ht2 (live : Live entry h mark inv (n+1) (k+1) st s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p)
    (heap : HT3.Children s) (table : HT3.Table s) :
    ∃ u v steps cycles, Steps image t steps cycles v ∧ steps ≤ 5833 ∧ cycles ≤ 6058 ∧
      AttachedEntry entry h s u n k a p ∧ HT3.Output p.2.2.2.val u v ∧
      (∀ x, RetryWord x ∨ Bitmap.Region x → v.getMem x = s.getMem x) := by
  obtain ⟨u,decode,hit⟩ := live.attached select pay
  have high : HT3.Table u := table.of_high fun x lo _ =>
    hit.keep x (.inl (.inr (by omega)))
  obtain ⟨v,l,c,walk,lim,cost,out⟩ := HT3.to_ht2 hit.pc hit.base p.2.2.2.isLt
    hit.coords.row hit.coords.cursor (hit.heap heap) high
  exact ⟨u,v,_,_,decode.trans walk,by omega,by omega,hit,out,
    fun x hx => (out.keep x hx).trans (hit.keep x hx)⟩

end Alias29.U2752.Signer.Scan
