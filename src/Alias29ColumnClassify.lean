import Alias29ColumnConditional
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Digest (Answer)

open Census Batch _root_.Alias29.Digest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
def numberOf (a : BitVec 256) : Answer := a.toFin
theorem answerLaw :
    𝒮[Counter92.uniform Answer] = 𝒮[numberOf <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext
  intro a
  have eq := probOutput_map_injective ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    (show Function.Injective numberOf from BitVec.equivFin.injective) (BitVec.equivFin.symm a)
  have ex : numberOf (BitVec.equivFin.symm a) = a := BitVec.equivFin.apply_symm_apply _
  rw [ex] at eq
  rw [eq,Counter92.uniform,@probOutput_uniformSample Answer (SampleableType.ofFintype Answer),
    probOutput_uniformSample,Fintype.card_congr BitVec.equivFin.toEquiv]
theorem transferMap {A B : Type} (g : A → B) (u v : ProbComp A) (e : 𝒮[u] = 𝒮[v]) :
    𝒮[g <$> u] = 𝒮[g <$> v] := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  exact R97ProbBase.evalSPMF_bind_left e _

theorem lawFor (f : Answer → Bool) (hne : Nonempty (pool f)) :
    𝒮[drawIf (f <$> Counter92.uniform Answer) (cond f hne)] = 𝒮[decodeLaw (screened f ∘ numberOf)] := by
  refine Eq.trans (splitCond f hne) ?_
  have e := transferMap (screened f) (Counter92.uniform Answer)
    (numberOf <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) answerLaw
  rw [Functor.map_map] at e
  exact e
variable (m : Mask (Fin 512)) (t : Carry)
def classify := screened (check m t) ∘ numberOf
theorem law :
    𝒮[drawIf (pass m t) (dist m t)] = 𝒮[decodeLaw (classify m t)] := by
  exact lawFor (check m t) (exists_live m t)
def wideClassify (a : Wide.SetData) := screened (Wide.good a t) ∘ numberOf
theorem wideLaw (a : Wide.SetData) :
    𝒮[drawIf (Wide.pass a t) (Wide.dist a t)] = 𝒮[decodeLaw (wideClassify t a)] := by
  exact lawFor (Wide.good a t) (Wide.exists_live a t)
#print axioms wideLaw
#print axioms law
end
end Short2755.Primary.RootGame.Alias29.External.Projection
