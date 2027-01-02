import Alias29ColumnDraws
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Digest (Answer)
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
section
open Finset
open scoped ENNReal Classical
variable {A : Type} [Fintype A] [Nonempty A] (f : A → Bool)
def pool := univ.filter (fun a => f a = true)
def cond (h : Nonempty (pool f)) : ProbComp A :=
  letI := h
  Subtype.val <$> Counter92.uniform (pool f)

theorem sameCond (h : Nonempty (pool f)) :
    𝒮[cond f h] = 𝒮[@unifFiber A Bool _ _ (SampleableType.ofFintype A) f true] := by
  letI : SampleableType A := SampleableType.ofFintype A
  letI := h
  apply evalSPMF_ext
  intro x
  by_cases e : f x = true
  · have hx : x ∈ pool f := mem_filter.mpr ⟨mem_univ _,e⟩
    have c := probOutput_map_injective (Counter92.uniform (pool f)) Subtype.val_injective (⟨x,hx⟩ : pool f)
    refine c.trans ?_
    rw [Counter92.uniform,@probOutput_uniformSample (pool f) (SampleableType.ofFintype (pool f)),Fintype.card_coe]
    have he := probOutput_unifFiber_self f x
    rw [e] at he
    exact he.symm
  · have ex : ∃ a, f a = true := by
      obtain ⟨a,ha⟩ := h
      exact ⟨a,(mem_filter.mp ha).2⟩
    letI : DecidableEq A := Classical.typeDecidableEq A
    rw [probOutput_unifFiber_ne f ex e,cond,probOutput_map_eq_tsum_ite]
    apply ENNReal.tsum_eq_zero.mpr
    intro y
    rw [if_neg]
    intro he
    exact e (he ▸ (mem_filter.mp y.2).2)

def screened (a : A) : Option A := if f a then some a else none
def drawIf (accept : ProbComp Bool) (dist : ProbComp A) :=
  accept >>= fun b => if b then some <$> dist else pure none
theorem splitCond (h : Nonempty (pool f)) :
    𝒮[drawIf (f <$> Counter92.uniform A) (cond f h)] = 𝒮[screened f <$> Counter92.uniform A] := by
  letI : SampleableType A := SampleableType.ofFintype A
  unfold drawIf
  conv_rhs => rw [map_eq_bind_pure_comp,Counter92.uniform,unif_fiber_split_bind f]
  apply evalSPMF_bind_congr_support
  intro b hb
  rw [support_map] at hb
  obtain ⟨a,_,rfl⟩ := hb
  cases he : f a
  · simp only [Bool.false_eq_true,if_false]
    rw [evalSPMF_bind_congr_support (unifFiber f false) (pure ∘ screened f)
      (fun _ => (pure none : ProbComp (Option A))) (fun x hx => ?_)]
    · exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
    · simp only [Function.comp,screened,mem_support_unifFiber f ⟨a,he⟩ hx,Bool.false_eq_true,if_false]
  · simp only [ite_true]
    rw [map_eq_bind_pure_comp, R97ProbBase.evalSPMF_bind_left (sameCond f h)]
    apply evalSPMF_bind_congr_support
    intro x hx
    simp only [Function.comp,screened,mem_support_unifFiber f ⟨a,he⟩ hx,ite_true]
#print axioms splitCond
end

open Census Batch _root_.Alias29.Digest
open scoped ENNReal Classical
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
