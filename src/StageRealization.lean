import MaskBill
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel)

theorem stages (hw : realized x seven (load i) w) (target : ordinaryTarget x seven)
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
  have cost (b : Item i x) (hb : b ∈ S) : lane x (paths i x b) u=l u :=
    congrFun (show route i x b=l from (mem_filter.mp (mem_filter.mp (sub hb)).1).2) u
  exact payAll i x seven u w (l u) d a S hw target inj prior cost ha

theorem realizationPays (hw : realized x seven (load i) w) (target : ordinaryTarget x seven)
    (hi : layer i=0) (last : ℕ → Curve) (nn : ∀ n j, 0 ≤ last n j) :
    exactBill i x last ≤ total (load i) seven w last :=
  transfer seven w last i x target nn (fun l _ =>
    laneLocal i x seven w l last hi nn (stages i x seven w hw target l))

#print axioms stages
#print axioms realizationPays
end
end Short2755.Primary.Trio.Track.Block
