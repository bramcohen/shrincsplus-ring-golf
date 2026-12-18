import Uniform2754CallsDirect

/-! On a good search, changing auxiliary completion cells preserves
even the ordered slot trace for every requested prefix length. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 2600

structure Agreement (s : Shp) (a b : Indexed s) : Prop where
  good : Goodn merkleNodeOf rsd s b.1
  inputs : lst merkleNodeOf rsd s a.1 = lst merkleNodeOf rsd s b.1
  values : vls merkleNodeOf rsd s a = vls merkleNodeOf rsd s b
  slots : ∀ d i k t, emit merkleNodeOf rsd s d i k t a.1 = emit merkleNodeOf rsd s d i k t b.1

def Aligned (s : Shp) (a b : Indexed s) := Goodn merkleNodeOf rsd s a.1 → Agreement s a b

theorem same (s : Shp) (a : Indexed s) : Aligned s a a :=
  fun h => ⟨h,rfl,rfl,fun _ _ _ _ => rfl⟩

theorem merge {s : Shp} {l r u v : Indexed s} {f g : Answers} (b n : ℕ)
    (hl : Aligned s l u) (hr : Aligned s r v)
    (hf : Goodn merkleNodeOf rsd (.join b n s s) (l,r) →
      ∀ i ∈ lst merkleNodeOf rsd (.join b n s s) (l,r), f i = g i) :
    Aligned (.join b n s s) ((l,r),f) ((u,v),g) := by
  intro h
  have eq := hf h
  simp only [Goodn] at h
  have x := hl h.1.1
  have y := hr h.1.2
  have e : lst merkleNodeOf rsd (.join b n s s) (l,r) =
      lst merkleNodeOf rsd (.join b n s s) (u,v) := by
    have xx := x.values
    have yy := y.values
    unfold vls at xx yy
    simp only [lst,xx,yy]
  constructor
  · simp only [Goodn,←x.values,←y.values]
    exact ⟨⟨x.good,y.good⟩,h.2⟩
  · exact e
  · simp only [vls,←e]
    exact List.map_congr_left fun i hi => congrArg merkleNodeOf (eq i hi)
  · intro d i k t
    simp only [emit,x.values,y.values,x.slots,y.slots]

variable (w : Width)

theorem aligned_half (a : Side w) (z z' : Answers) :
    Aligned (halfShape w) (sideTape w (a,z)) (sideTape w (a,z')) := by
  refine merge (l:=((),a.1.1 0)) (r:=((),a.1.2 0)) (s:=.tip 5)
    (f:=(sideTape w (a,z)).2) (g:=(sideTape w (a,z')).2)
    0 (HSize w) (same _ _) (same _ _) ?_
  intro h i hi
  change i ∈ lst merkleNodeOf rsd (halfShape w) (tips w a.1) at hi
  rw [half_inputs w a.1 h] at hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact (side_lookup w a z j).trans (side_lookup w a z' j).symm

theorem aligned_owner (a : Bundle w) (z z' : Pads) :
    Aligned (privateShape w) (ownerTape w (a,z)) (ownerTape w (a,z')) := by
  refine merge (f:=(ownerTape w (a,z)).2) (g:=(ownerTape w (a,z')).2)
    0 (rootCount w) (aligned_half w a.1.1 z.1.1 z'.1.1) (aligned_half w a.1.2 z.1.2 z'.1.2) ?_
  intro h i hi
  change i ∈ lst merkleNodeOf rsd (privateShape w) (subTape w (a.1,z.1)) at hi
  rw [owner_inputs w a.1 z.1 h] at hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact (owner_lookup w a z j).trans (owner_lookup w a z' j).symm

#print axioms merge
#print axioms aligned_owner
end
end Uniform2754.Calls.Wire
