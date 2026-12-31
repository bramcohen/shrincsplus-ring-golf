import RootIntegrationRetry
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7000
def gate (c : Location → Residue) : Accepted ↪ Digest where
 toFun a := encode (a,c (acceptSplit a).1)
 inj' _ _ e := congrArg Prod.fst (encode.injective e)
theorem fullRate (c : Location → Residue) : rate (gate c) = Alt131.acc := by
 have h := probability (c ⟨0,by decide⟩)
 unfold accepted at h
 unfold rate
 rw [card_map,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
 rw [card_map] at h
 exact h
#print axioms fullRate
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
