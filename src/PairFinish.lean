import PairCombine
import PairBatch0
import PairBatch1
import PairBatch2
import PairBatch3
import PairBatch4
import PairBatch5
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 150000000
def known : Mask → Mask → ℕ
  | (false,false,false), (false,false,false) => v00
  | (false,false,false), (true,false,false) => v10
  | (false,false,false), (false,true,false) => v20
  | (false,false,false), (true,true,false) => v30
  | (false,false,false), (false,false,true) => v40
  | (false,false,false), (true,false,true) => v50
  | (false,false,false), (false,true,true) => v60
  | (false,false,false), (true,true,true) => v70
  | (true,false,false), (false,false,false) => v10
  | (true,false,false), (true,false,false) => v11
  | (true,false,false), (false,true,false) => v21
  | (true,false,false), (true,true,false) => v31
  | (true,false,false), (false,false,true) => v41
  | (true,false,false), (true,false,true) => v51
  | (true,false,false), (false,true,true) => v61
  | (true,false,false), (true,true,true) => v71
  | (false,true,false), (false,false,false) => v20
  | (false,true,false), (true,false,false) => v21
  | (false,true,false), (false,true,false) => v22
  | (false,true,false), (true,true,false) => v32
  | (false,true,false), (false,false,true) => v42
  | (false,true,false), (true,false,true) => v52
  | (false,true,false), (false,true,true) => v62
  | (false,true,false), (true,true,true) => v72
  | (true,true,false), (false,false,false) => v30
  | (true,true,false), (true,false,false) => v31
  | (true,true,false), (false,true,false) => v32
  | (true,true,false), (true,true,false) => v33
  | (true,true,false), (false,false,true) => v43
  | (true,true,false), (true,false,true) => v53
  | (true,true,false), (false,true,true) => v63
  | (true,true,false), (true,true,true) => v73
  | (false,false,true), (false,false,false) => v40
  | (false,false,true), (true,false,false) => v41
  | (false,false,true), (false,true,false) => v42
  | (false,false,true), (true,true,false) => v43
  | (false,false,true), (false,false,true) => v44
  | (false,false,true), (true,false,true) => v54
  | (false,false,true), (false,true,true) => v64
  | (false,false,true), (true,true,true) => v74
  | (true,false,true), (false,false,false) => v50
  | (true,false,true), (true,false,false) => v51
  | (true,false,true), (false,true,false) => v52
  | (true,false,true), (true,true,false) => v53
  | (true,false,true), (false,false,true) => v54
  | (true,false,true), (true,false,true) => v55
  | (true,false,true), (false,true,true) => v65
  | (true,false,true), (true,true,true) => v75
  | (false,true,true), (false,false,false) => v60
  | (false,true,true), (true,false,false) => v61
  | (false,true,true), (false,true,false) => v62
  | (false,true,true), (true,true,false) => v63
  | (false,true,true), (false,false,true) => v64
  | (false,true,true), (true,false,true) => v65
  | (false,true,true), (false,true,true) => v66
  | (false,true,true), (true,true,true) => v76
  | (true,true,true), (false,false,false) => v70
  | (true,true,true), (true,false,false) => v71
  | (true,true,true), (false,true,false) => v72
  | (true,true,true), (true,true,false) => v73
  | (true,true,true), (false,false,true) => v74
  | (true,true,true), (true,false,true) => v75
  | (true,true,true), (false,true,true) => v76
  | (true,true,true), (true,true,true) => v77
theorem arithmetic : totalInt known = (columnNat positive : ℤ) - columnNat negative := by
  simp only [totalInt,Fintype.sum_prod_type,Fintype.sum_bool]
  decide +kernel
theorem complete : ∀ m n, block m n = known m n := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z
  · exact check00
  · exact (swapped (false,false,false) (false,false,true)).trans check40
  · exact (swapped (false,false,false) (false,true,false)).trans check20
  · exact (swapped (false,false,false) (false,true,true)).trans check60
  · exact (swapped (false,false,false) (true,false,false)).trans check10
  · exact (swapped (false,false,false) (true,false,true)).trans check50
  · exact (swapped (false,false,false) (true,true,false)).trans check30
  · exact (swapped (false,false,false) (true,true,true)).trans check70
  · exact check40
  · exact check44
  · exact check42
  · exact (swapped (false,false,true) (false,true,true)).trans check64
  · exact check41
  · exact (swapped (false,false,true) (true,false,true)).trans check54
  · exact check43
  · exact (swapped (false,false,true) (true,true,true)).trans check74
  · exact check20
  · exact (swapped (false,true,false) (false,false,true)).trans check42
  · exact check22
  · exact (swapped (false,true,false) (false,true,true)).trans check62
  · exact check21
  · exact (swapped (false,true,false) (true,false,true)).trans check52
  · exact (swapped (false,true,false) (true,true,false)).trans check32
  · exact (swapped (false,true,false) (true,true,true)).trans check72
  · exact check60
  · exact check64
  · exact check62
  · exact check66
  · exact check61
  · exact check65
  · exact check63
  · exact (swapped (false,true,true) (true,true,true)).trans check76
  · exact check10
  · exact (swapped (true,false,false) (false,false,true)).trans check41
  · exact (swapped (true,false,false) (false,true,false)).trans check21
  · exact (swapped (true,false,false) (false,true,true)).trans check61
  · exact check11
  · exact (swapped (true,false,false) (true,false,true)).trans check51
  · exact (swapped (true,false,false) (true,true,false)).trans check31
  · exact (swapped (true,false,false) (true,true,true)).trans check71
  · exact check50
  · exact check54
  · exact check52
  · exact (swapped (true,false,true) (false,true,true)).trans check65
  · exact check51
  · exact check55
  · exact check53
  · exact (swapped (true,false,true) (true,true,true)).trans check75
  · exact check30
  · exact (swapped (true,true,false) (false,false,true)).trans check43
  · exact check32
  · exact (swapped (true,true,false) (false,true,true)).trans check63
  · exact check31
  · exact (swapped (true,true,false) (true,false,true)).trans check53
  · exact check33
  · exact (swapped (true,true,false) (true,true,true)).trans check73
  · exact check70
  · exact check74
  · exact check72
  · exact check76
  · exact check71
  · exact check75
  · exact check73
  · exact check77
theorem allBins : Bins := packedBins (equivalent known complete arithmetic)

theorem actualColumns (n : ℕ) (hn : n ≤ 27) :
    law n id = exactMean n ∧ FullGuard.second n = secondNum n / (1020:ℚ)^(n+2) :=
  certified allBins n hn

#print axioms allBins
#print axioms actualColumns
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
