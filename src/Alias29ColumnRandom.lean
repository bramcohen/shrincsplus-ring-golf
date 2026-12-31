import Alias29ColumnOpponent
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
  (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
  𝒮[mx >>= f] = 𝒮[mx >>= g] := by
 apply evalSPMF_ext; intro y
 rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
 apply tsum_congr; intro x
 by_cases hx : x ∈ support mx
 · congr 1
   rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
 · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
   rw [hz, zero_mul, zero_mul]
def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) : ProbComp (α → β) :=
 match L with
 | [] => pure (fun _ => dflt)
 | a :: rest => do
     let v ← m a
     let f ← sampleFnD rest dflt m
     return Function.update f a v
noncomputable def allOf (α : Type) [Finite α] : List α := (Fintype.ofFinite α).elems.toList
noncomputable def tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) : ProbComp (α → β) := sampleFnD (allOf α) default m
noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
  ProbComp α := by
 classical
 exact if h : ∃ a, f a = b then
  haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
  Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
 else ($ᵗ α : ProbComp α)
theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
  (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := by
 classical
 unfold unifFiber
 have h : ∃ a', f a' = f a := ⟨a, rfl⟩
 rw [dif_pos h]
 have : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
 have hinj := probOutput_map_injective
  (@uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a}))
  (Subtype.val_injective) (⟨a, rfl⟩ : {a' // f a' = f a})
 refine hinj.trans ?_
 rw [@probOutput_uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a})]
 congr 2; rw [Fintype.card_subtype]
theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
  {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := by
 classical
 unfold unifFiber
 rw [dif_pos hb, probOutput_map_eq_tsum_ite]
 refine ENNReal.tsum_eq_zero.mpr fun x => ?_
 rw [if_neg]; rintro rfl; exact hne x.2
theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
  {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := by
 classical
 unfold unifFiber at ha
 rw [dif_pos hb, support_map] at ha
 obtain ⟨x, _, rfl⟩ := ha; exact x.2
theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
  𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := by
 classical
 apply evalSPMF_ext; intro a
 rw [probOutput_bind_eq_tsum, tsum_eq_single (f a)]
 · rw [probOutput_unifFiber_self, probOutput_map, probEvent_uniformSample, probOutput_uniformSample]
   have hF : ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞) ≠ 0 := by
    have : 0 < (Finset.univ.filter fun a' => f a' = f a).card := Finset.card_pos.mpr ⟨a, by simp⟩
    exact_mod_cast this.ne'
   rw [div_eq_mul_inv, mul_comm ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hF (ENNReal.natCast_ne_top _), mul_one]
 · intro b hb
   by_cases hex : ∃ a', f a' = b
   · rw [probOutput_unifFiber_ne f hex (Ne.symm hb), mul_zero]
   · rw [probOutput_map_eq_tsum_ite]
     have : ∀ x : α, (if b = f x then Pr[= x | ($ᵗ α : ProbComp α)] else 0) = 0 := by
      intro x; rw [if_neg]; rintro rfl; exact hex ⟨x, rfl⟩
     simp only [this, tsum_zero, zero_mul]
theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
  (k : α → ProbComp γ) :
  𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := by
 rw [R97ProbBase.evalSPMF_bind_left (unif_fiber_split f) k, bind_assoc]
attribute [irreducible] unifFiber
#print axioms unif_fiber_split
end Short2755.Primary.RootGame.Alias29.External.Projection
