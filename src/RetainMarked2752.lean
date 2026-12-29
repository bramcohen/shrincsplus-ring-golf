import RetainPosition2752
import RetainWalkEval2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536


def markedStates (q : ℕ) (front : Bool) : Finset Marked :=
  (range (q+1)).biUnion fun k =>
    (range (q-k+1)).biUnion fun x =>
      (range (q-k-x+1)).biUnion fun y =>
        (range ((if front then 0 else q-k-x-y)+1)).biUnion fun z =>
          (range (min x 1+1)).biUnion fun a =>
            (range (min y 1+1)).biUnion fun b =>
              (range (min z 1+1)).image fun c => (⟨⟨k,x,y,z⟩,a,b,c⟩ : Marked)

theorem front_eq (q : ℕ) : markedStates q true = (allMarked q).image young := by
  ext s
  simp only [markedStates, allMarked, mem_biUnion, mem_image, mem_range, if_true]
  constructor
  · rintro ⟨k,hk,x,hx,y,hy,z,hz,a,ha,b,hb,c,hc,rfl⟩
    have ez : z = 0 := by omega
    have ec : c = 0 := by omega
    subst z
    subst c
    exact ⟨_, ⟨k,hk,x,hx,y,hy,0,by omega,a,ha,b,hb,0,by omega,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k,hk,x,hx,y,hy,z,_,a,ha,b,hb,c,_,rfl⟩, rfl⟩
    exact ⟨k,hk,x,hx,y,hy,0,by omega,a,ha,b,hb,0,by omega,rfl⟩

def evalMarked (q : ℕ) (front : Bool) (f : Marked → ℕ) :=
  addRange (fun k => addRange (fun x => addRange (fun y => addRange (fun z =>
    addRange (fun a => addRange (fun b => addRange (fun c =>
      f ⟨⟨k,x,y,z⟩,a,b,c⟩) (min z 1+1)) (min y 1+1)) (min x 1+1))
      ((if front then 0 else q-k-x-y)+1)) (q-k-x+1)) (q-k+1)) (q+1)

private theorem fiber (s : Finset ℕ) (t : ℕ → Finset Marked) (read : Marked → ℕ)
    (h : ∀ i ∈ s, ∀ m ∈ t i, read m = i) (f : Marked → ℕ) :
    ∑ m ∈ s.biUnion t, f m = ∑ i ∈ s, ∑ m ∈ t i, f m :=
  sum_biUnion fun i hi j hj ne => disjoint_left.mpr fun m h₁ h₂ =>
    ne ((h i hi m h₁).symm.trans (h j hj m h₂))

theorem evalMarked_eq (q : ℕ) (front : Bool) (f : Marked → ℕ) :
    evalMarked q front f = ∑ m ∈ markedStates q front, f m := by
  simp only [evalMarked, addRange_eq, markedStates]
  symm
  refine (fiber _ _ (fun m => m.base.lit) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨x,_,y,_,z,_,a,_,b,_,c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun k _ => ?_
  refine (fiber _ _ (fun m => m.base.one) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨y,_,z,_,a,_,b,_,c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun x _ => ?_
  refine (fiber _ _ (fun m => m.base.two) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨z,_,a,_,b,_,c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun y _ => ?_
  refine (fiber _ _ (fun m => m.base.three) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨a,_,b,_,c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun z _ => ?_
  refine (fiber _ _ (fun m => m.one) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨b,_,c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun a _ => ?_
  refine (fiber _ _ (fun m => m.two) ?_ _).trans ?_
  · intro i _ m hm
    simp only [mem_biUnion, mem_image] at hm
    obtain ⟨c,_,rfl⟩ := hm
    rfl
  refine sum_congr rfl fun b _ => ?_

  exact sum_image fun _ _ _ _ h => congrArg Marked.three h

def evalStage (R : ℕ) (i : Fin 3) (q : ℕ) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := evalWalk 5 u q (terminal R i q false) (7-(b.val+1))
  evalMarked q true fun y =>
    addRange (evalCost 5 u b.val q (Paired.Duty.start y) false false
      (incoming q u b.val 14 y (V y)) G) (q+1)

theorem evalStage_eq (R : ℕ) (i : Fin 3) (q : ℕ) (b : Fin 11) (V : Marked → ℕ) :
    evalStage R i q b V = stageTotal R i q b V := by
  simp only [evalStage, evalMarked_eq, front_eq, addRange_eq, evalWalk_eq, evalCost_eq, stageTotal]

def evalNumerator (D : Books) (R : ℕ) (i : Fin 3) (q e t p : ℕ) :=
  if p = 0 then
    evalMarked q false fun s => pay (prescribed D (Event.width i) q e t 6 s)
      (terminal R i q true false false (Paired.Duty.start s))
  else
    let b : Fin 11 := ⟨7-p, by omega⟩
    evalStage R i q b (encodeYoung q (prescribed D (Event.width i) q e t (b.val-1)))

theorem evalNumerator_eq (D : Books) (R : ℕ) (i : Fin 3) (q e t p : ℕ) :
    evalNumerator D R i q e t p = numerator D R i q e t p := by
  have all : markedStates q false = allMarked q := rfl
  simp only [evalNumerator, numerator, evalStage_eq, evalMarked_eq, all, pay_eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
