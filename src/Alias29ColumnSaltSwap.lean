import Alias29ColumnDraws
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2300
set_option exponentiation.threshold 10000
def writeStart (a : BitVec 256) (s : Salt) :=
  BitVec.ofNat 256 (a.toNat / 2^92 * 2^92 + s.val)

theorem writeNat (a : BitVec 256) (s : Salt) :
    (writeStart a s).toNat = a.toNat / 2^92 * 2^92 + s.val := by
  rw [writeStart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have u : a.toNat < 2^256 := a.isLt
  have v : s.val < 2^92 := ZMod.val_lt _
  omega
theorem start_write (a : BitVec 256) (s : Salt) : start (writeStart a s) = s := by
  apply ZMod.val_injective
  rw [start,ZMod.val_natCast,writeNat]
  have v : s.val < 2^92 := ZMod.val_lt _
  omega
theorem write_back (a : BitVec 256) (s : Salt) : writeStart (writeStart a s) (start a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [writeNat,writeNat,start,ZMod.val_natCast]
  have v : s.val < 2^92 := ZMod.val_lt _
  omega

def startSwap : (BitVec 256 × Salt) ≃ (BitVec 256 × Salt) :=
  let f := fun p : BitVec 256 × Salt => (writeStart p.1 p.2,start p.1)
  have e : Function.Involutive f := by
    intro p
    simp only [f,write_back,start_write]
  ⟨f,f,e,e⟩

theorem uniformPerm {A B C : Type} [Fintype A] [Fintype B] [SampleableType A] [SampleableType B]
    (e : (A × B) ≃ (A × B)) (f : A × B → ProbComp C) :
    𝒮[($ᵗ A) >>= fun x => ($ᵗ B) >>= fun y => f (e (x,y))] =
    𝒮[($ᵗ A) >>= fun x => ($ᵗ B) >>= fun y => f (x,y)] := by
  apply evalSPMF_ext
  intro c
  simp only [probOutput_bind_eq_tsum,tsum_fintype,probOutput_uniformSample,Finset.mul_sum]
  let r : A × B → ℝ≥0∞ := fun z => (Fintype.card A : ℝ≥0∞)⁻¹ * ((Fintype.card B : ℝ≥0∞)⁻¹ * Pr[= c | f z])
  have p := Equiv.sum_comp e r
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at p
  exact p
#print axioms uniformPerm
#print axioms startSwap
end
end Short2755.Primary.RootGame.Alias29.External.Projection
