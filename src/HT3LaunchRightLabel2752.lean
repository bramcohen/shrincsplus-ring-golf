import HT3LaunchGroupRecords2752
import HT3LaunchRefillTable2752

/-! The original label of frame 513 survives both new subtrees, the
retry and the nonempty append at frame 512. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s o t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem Decision64.right_label (d : Decision64 m h s t u v x z)
    (b : SecondInsertion m h s o t u) (old : label o 0x4bbcb8 = 0) :
    label z 0x4bbcb8 = 0 := by
  obtain ⟨_,_,_,_,_,_,earlier,_,asc,_,_,_,_,_,_,down,_⟩ := d.before.seek.trace
  have saved := d.before.group.other_record (q := 0x4bbcd0) (by decide) (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold outsideRecord <;> decide)
  have same : z.getMem 0x4bbcd0 = o.getMem 0x4bbcd0 :=
    (d.compared.keep _ (by decide)).trans (saved.trans
      ((congrFun down.mem _).trans ((asc.keep _ (by decide)).trans
        ((earlier.join.keep _ (by decide) (by decide) (by decide) (by decide)).trans
          (b.keep _ (by unfold fourthSafe; decide) (by decide) (by decide))))))
  change (extractWord32 (z.getMem 0x4bbcd0) 0).zeroExtend 64 = _
  rw [same]
  exact old

/-- Select the first comparison with its live cursor and the original
right label on the same run. -/
theorem prepare_label (r : Loaded m h seed ra sp s) :
    ∃ x z k, Runs m h s z (1267+k) (3178+k) 13 ∧ k ≤ 30 ∧
      Prepared m h s x z ∧ label z 0x4bbcb8 = 0 := by
  obtain ⟨o,k,front,le,old,zero,a⟩ := r.fourth_seek_label
  obtain ⟨t,u,right,b⟩ := a.second_insert r
  obtain ⟨v,up,fifth⟩ := b.fifth a r
  obtain ⟨x,z,path,d⟩ := decide64 fifth r
  have run := LeafAll.join (LeafAll.join front right) (LeafAll.join up path)
  refine ⟨x,z,k,LeafAll.price_eq run (by omega) (by omega) rfl,le,
    ⟨d.saved b old,?_,o,t,u,v,k,a,b,d⟩,d.right_label b zero⟩
  intro q bank
  exact (d.marks q bank).trans ((fifth.marks q bank).trans
    ((b.marks q bank).trans (a.marks q bank)))

/-- The original right slot is above the entire two-slot scan, so
neither outcome of the twin check can change its label. -/
theorem Compared256.right_label (a : Compared256 m h s z y t k) :
    label t 0x4bbcb8 = label z 0x4bbcb8 := by
  obtain ⟨_,_,_,back,_,_,_,_,out⟩ := a.source.trace
  rw [label,word,a.result.keep _ (by decide),out.above _ (by decide),
    back.keep _ (by decide) (by decide)]
  rfl

#print axioms Decision64.right_label
#print axioms prepare_label
#print axioms Compared256.right_label
end Alias29.U2752.HT3.Launch.Group
