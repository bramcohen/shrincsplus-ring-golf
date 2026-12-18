import Uniform2754ChainRadiusProofJointTensor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint
open Polynomial

def pointTest (m t D J a : ℕ) : Assignment.Eval :=
  fun i j => (2048:ℚ)^i * if a=m+29*t ∧ i=D+J ∧ j=J then 1 else 0

theorem pointExpand (m t D J a : ℕ) (L : List Assignment.Block) :
    Assignment.aggregate L (pointTest m t D J a) =
    (if a=m+29*t then (2048:ℚ)^(D+J) else 0) *
      Assignment.aggregate L (fun i j => if i=D+J ∧ j=J then 1 else 0) := by
  rw [←aggregateFactor]
  apply congrArg (Assignment.aggregate L)
  funext i j
  unfold pointTest
  by_cases h : i=D+J
  · subst i
    split_ifs <;> simp_all
  simp [h]

theorem pointRestore (m t D J a : ℕ) (L : List PoolBlock)
    (ok : ∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1) :
    Assignment.aggregate ((restore L).map blocks) (pointTest m t D J a) =
      pairTest m t D J a L := by
  let b := width L + width (restore L) + J + 1
  let R := pack 1 (L.map (terms b)) + 1
  have hz : ∀ c ∈ restore L,c.recent ≤ 1 := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ kindsList,k.2 ≤ 1 by decide) k hk
  have e (r : ℕ) : pack r ((restore L).map (terms b)) = pack r (L.map (terms b)) := by
    rw [←packed,←packed,seriesRestore _ L ok]
  change _ = Assignment.aggregate (L.map blocks) (pointTest m t D J a)
  have s : pack 1 (L.map (terms b)) < R := Nat.lt_succ_self _
  rw [pointExpand,pointExpand,point b _ hz (by unfold b;omega) R _ _ (by unfold b;omega)
    (by rw [e];exact s),point b L (fun c hc => (ok c hc).2) (by unfold b;omega) R _ _
    (by unfold b;omega) s,e]

def coldCodes : List Code :=
  [(1,0,1,0),(1,0,2,0),(1,0,4,0),(1,0,8,0),(2,0,2,0),(4,0,4,0),(8,0,8,0)]
def hotCodes : List Code := [(2,1,2,1),(4,1,4,1),(8,0,8,1)]
def coldGroups (freq : Code → ℕ) := coldCodes.map (groupOf 1 0 28 freq)
def hotGroups (freq : Code → ℕ) := hotCodes.map (groupOf 1 0 28 freq)

def pairCell (freq : Code → ℕ) (m t D J : ℕ) :=
  binSum (catalogue freq) (fun x => Assignment.aggregate (residual freq x)
    (pointTest m t D J (position 1 0 28 x.1)))

theorem pairJoint (freq : Code → ℕ) (m t D J : ℕ) :
    pairCell freq m t D J =
      jointSweep ((coldGroups freq).map (setLane 1)++(hotGroups freq).map (setLane 29))
        (pairTest m t D J) := by
  have eq : (coldGroups freq).map (setLane 1) ++ (hotGroups freq).map (setLane 29) =
      ten.map (groupOf 1 0 28 freq) := rfl
  rw [eq,pairCell]
  refine mapCodes 1 0 28 freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  rw [restoreResidual ok]
  exact pointRestore m t D J _ _ ok.2.2

theorem pairCoefficient (freq : Code → ℕ) (m t D J : ℕ)
    (cn : span (coldGroups freq) ≤ 28) (hn : span (hotGroups freq) ≤ 28)
    (hm : m ≤ 28) (ht : t ≤ 28)
    (safeC : jointPack 29 1 ((coldGroups freq).map (setLane 1)) < 2^128)
    (safeH : jointPack 28 1 ((hotGroups freq).map (setLane 1)) < 2^128) :
    pairCell freq m t D J =
      lanePrice (coldGroups freq) 0 m D * lanePrice (hotGroups freq) 1 t J := by
  rw [pairJoint]
  apply pairRead _ _ _ _ _ _ cn hn hm ht _ _ safeC safeH
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ coldCodes,k.2.2.2=0 by decide) k hk
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  exact (show ∀ k ∈ hotCodes,k.2.2.2=1 by decide) k hk

#print axioms pairCoefficient
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
