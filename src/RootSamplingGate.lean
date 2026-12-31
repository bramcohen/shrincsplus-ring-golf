import RootIntegrationDecode
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7000
def gate (c : Location → Residue) : Accepted ↪ Digest where
 toFun a := encode (a,c (acceptSplit a).1)
 inj' _ _ e := congrArg Prod.fst (encode.injective e)
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
