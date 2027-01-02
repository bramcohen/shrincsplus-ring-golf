import HT3LaunchRightLabel2752

/-! On an actual loaded run, a miss at frame 64 leads to a match
at frame 256. Both records compared there have label zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x z t : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i : Nat}

structure AfterRefill (m : Mode) (h : Hash) (s x z t : MachineState) (i : Nat) : Prop where
  source : Prepared m h s x z
  run : Runs m h z t i (i+147) 1
  marks : ∀ q, Retained.Bank q → t.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ label t 0x4bbcb8 = 0 ∧ Pair256 m t ∧
      ∃ y k, i = 207+k ∧ Runs m h z y (182+k) (329+k) 1 ∧ Compared256 m h s z y t k) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ i = 140 ∧ NextGroup m h s x z t)

theorem AfterRefill.cost (a : AfterRefill m h s x z t i) :
    i = 140 ∨ i = 216 ∨ i = 218 ∨ i = 219 := by
  rcases a.outcome with ⟨_,_,_,_,k,eq,_,b⟩ | ⟨_,eq,_⟩
  · have choices := b.source.price
    omega
  · exact .inl eq

theorem Prepared.after_refill (a : Prepared m h s x z) (r : Loaded m h seed ra sp s)
    (zero : label z 0x4bbcb8 = 0) : ∃ t i, AfterRefill m h s x z t i := by
  by_cases hit : label x 0x3c5790 = label x 0x3c3030
  · obtain ⟨_,_,_,_,_,_,_,d⟩ := a.trace
    obtain ⟨t,path,next⟩ := d.next r hit
    exact ⟨t,140,a,path,next.marks,.inr ⟨hit,rfl,next⟩⟩
  obtain ⟨y,k,path,refilled⟩ := a.refill r hit
  obtain ⟨t,b⟩ := refilled.compare
  have same := b.right_label.trans zero
  have run := LeafAll.join path (LeafAll.steps b.run)
  exact ⟨t,207+k,a,LeafAll.price_eq run (by omega) (by omega) rfl,b.marks,
    .inl ⟨hit,same,b.table r same,y,k,rfl,path,b⟩⟩

#print axioms AfterRefill.cost
#print axioms Prepared.after_refill
end Alias29.U2752.HT3.Launch.Group
