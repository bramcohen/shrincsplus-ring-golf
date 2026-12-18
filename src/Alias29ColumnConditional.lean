import Alias29ColumnDraws
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Digest (Answer)

open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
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
end Short2755.Primary.RootGame.Alias29.External.Projection
