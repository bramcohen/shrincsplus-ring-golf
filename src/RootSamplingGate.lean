import RootIntegrationActual
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7000

-- A fixed pre-trial state may choose the top carry from the decoded position.
def gate (c : Location → Residue) : Accepted ↪ Digest where
  toFun a := encode (a,c (acceptSplit a).1)
  inj' _ _ e := congrArg Prod.fst (encode.injective e)

theorem agrees (c : Location → Residue) (l : Location) (x : Draw) :
    gate c (acceptSplit.symm (l,x)) = drawAt (c l) l x := by
  change encode (_, c (acceptSplit (acceptSplit.symm (l,x))).1) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem accepts (c : Location → Residue) (z : Residue) (l : Location) (x : Draw) :
    drawAt z l x ∈ Set.range (gate c) ↔ z = c l := by
  constructor
  · rintro ⟨a,ha⟩
    have e : (a,c (acceptSplit a).1) = (acceptSplit.symm (l,x),z) :=
      encode.injective ha
    obtain ⟨rfl',e'⟩ := Prod.mk.inj e
    simpa [rfl'] using e'.symm
  · rintro rfl
    exact ⟨_,agrees c l x⟩

theorem fullRate (c : Location → Residue) : rate (gate c) = Alt131.acc := by
  have h := probability (c ⟨0,by decide⟩)
  unfold accepted at h
  unfold rate
  rw [card_map,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [card_map] at h
  exact h

#print axioms accepts
#print axioms fullRate
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
