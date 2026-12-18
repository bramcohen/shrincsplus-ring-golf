import SiblingMasks
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel)

theorem stages (hi : layer i=0) (hw : realized x seven (load i) w) (target : ordinaryTarget x seven)
    (l : Lane) (d : Shifts 14) :
    chargesStage i x seven w l d := by
  intro M t ht S sub agree inj
  let u : Fin 14 := ⟨t,ht⟩
  have f : stageAt t=u := atFin u
  have fee : laneFee i seven w l d t=stepFee (load i) seven w t (l u) (d u) := by
    unfold laneFee boundFactor
    rw [f]
    exact congrArg (fun y => stepFee (load i) seven w t (l y) (d u)) f
  rw [fee]
  simp only [labelledFee,f]
  rcases S.eq_empty_or_nonempty with z | ⟨a,ha⟩
  · rw [z,sum_empty]
    exact feeNN _ _ _ _ _ _
  have prior (b : Item i x) (hb : b ∈ S) : commonBefore i x a b t :=
    ⟨(mem_filter.mp (sub ha)).2.trans (mem_filter.mp (sub hb)).2.symm,agree a ha b hb⟩
  have cost (b : Item i x) (hb : b ∈ S) : pairedLane i x (paths i x b) u=l u :=
    congrFun (show pathOf i x b=l from (mem_filter.mp (mem_filter.mp (sub hb)).1).2) u
  exact payAll i x seven u w (l u) d a S hi hw target inj prior cost ha


theorem pays (hi : layer i=0) (h : load i ≤ 18) (hw : realized x seven (load i) w)
    (target : ordinaryTarget x seven) :
    ordinaryBill i x seven ≤ Block.total (load i) seven w (lastCurve i) :=
  transfer i x hi h seven w target
    (fun l _ d => perShift i x seven w l d (stages i x seven w hi hw target l d))

#print axioms pays
end
end Short2755.Primary.Trio.Track.Sibling
