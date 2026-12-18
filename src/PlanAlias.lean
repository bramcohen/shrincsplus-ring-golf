import PlanAge
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

variable {q : ℕ} (x : Phys) (B : Fin q → Path) (j : Fin q) (seven : Bool)

theorem aliasLimit (h : ordinaryTarget x seven) (w : echo x (B j)≠none) :
    aliasUnit seven (restAge x (B j)) ≤ unitRate x B seven 13 j := by
  rcases ordinaryLast x (B j) h.1 h.2.1 w with z|⟨n,g,e,c,t,gap,hg,_⟩
  · have r := z.2.2.trans (by decide : (2:ℕ)^44=2*2^43)
    rw [fromAge x _ _ r]
    exact le_trans (by norm_num [aliasUnit,dormant]) (oldRate x B j seven 13).1
  rw [fromAge _ _ _ hg,aliasStage _ (by omega),if_neg (by omega : ¬g<7),
      show 42-g=n by omega]
  have lim : offset 13 ≤ 43 := by decide
  split
  · rename_i k
    have u := departureFlag x B j n 43 13 (by decide) lim (by decide) (by omega) t gap (by omega)
    have y : j∈youngBin x B 13 := by
      rw [youngBin,if_pos rfl,Y]
      rw [k] at u
      exact u.1
    have ne := (bins x B 13 (by decide) h).2.2.2.2
    rw [unitRate,if_neg (show j∉oldBin x B 13 from
      fun a => disjoint_left.mp ne (mem_union_right _ a) y),if_pos y]
  · exact stageRate x B j seven n 43 13 (by decide) lim (by decide) (by omega) t gap

#print axioms aliasLimit
end
end Short2755.Primary.Trio.Track.Block
