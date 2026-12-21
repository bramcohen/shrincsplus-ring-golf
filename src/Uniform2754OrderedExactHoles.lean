import Uniform2754ChainRepairPhysicalRankMean
import Uniform2754LatePrefixRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)

abbrev WordAt (j : Fin 11) := Fin (radix j.val)

def beats (z x : WordAt j) (r : Run) (d : Fin 4) :=
  r≠.dark ∧ digitAt j.val z (4*j.val+d.val) <
    (r.atSlot d.val).bid (digitAt j.val z (4*j.val+d.val))
      (digitAt j.val x (4*j.val+d.val))

def hit (z : WordAt j) (x : Fin n → WordAt j) (d : Fin 4) :=
  ∃ i,beats j z (x i) (Y i) d

def asList (E : Finset (Fin 4)) :=
  ([0,1,2,3] : List (Fin 4)).filter (fun d => decide (d∈E))

theorem listMem (E : Finset (Fin 4)) (d : Fin 4) :
    d ∈ asList E ↔ d∈E := by
  have hd : d ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases d <;> simp
  simp only [asList,List.mem_filter,hd,true_and,decide_eq_true_eq]

theorem asHoles (z : WordAt j) (x : Fin n → WordAt j) :
    holesRow j Y (x,z) = asList (univ.filter fun d => ¬hit j Y z x d) := by
  unfold holesRow asList
  apply List.filter_congr
  intro d _
  rw [decide_eq_decide,Finset.mem_filter]
  simp only [participants,mem_filter,mem_univ,true_and,hit,beats]

theorem exactHoles (z : WordAt j) (x : Fin n → WordAt j) (E : Finset (Fin 4)) :
    asList E = holesRow j Y (x,z) ↔ RankMask.accepts (hit j Y z x) Eᶜ E := by
  rw [asHoles]
  constructor
  · intro eq
    have test (d : Fin 4) : d∈E ↔ ¬hit j Y z x d := by
      rw [←listMem,eq,listMem]
      simp only [mem_filter,mem_univ,true_and]
    refine ⟨fun d hd => Classical.byContradiction fun no => mem_compl.mp hd ((test d).mpr no),
      fun d hd => (test d).mp hd⟩
  intro ok
  apply congrArg asList
  ext d
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨ok.2 d,fun no => Classical.byContradiction fun out => no (ok.1 d (mem_compl.mpr out))⟩

#print axioms exactHoles
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
