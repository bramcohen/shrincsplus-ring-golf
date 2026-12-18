import Uniform2754ChainRadiusProofJointGroup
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

def stock (freq : Code → ℕ) (cs : List Code) : Data8 :=
  (cs.map fun c => freq c • feature c).sum

def position (p y h : ℕ) (a : Data8) :=
  p*a .count + y*a .young + h*a .age

def groupOf (p y h : ℕ) (freq : Code → ℕ) (c : Code) : Group :=
  ⟨freq c,c.1,c.2.2.1,c.2.2.2,position p y h (feature c)⟩

def poolCounts (cs : List PoolBlock) (k : ℚ × ℕ) :=
  (cs.map fun t => if ((t.unit:ℚ)/2048,t.recent)=k then t.n else 0).sum

def Compatible (freq : Code → ℕ) (cs : List Code) (x : Summary8) (L : List PoolBlock) :=
  Reached freq cs x ∧
    (∀ k, poolCounts L k + x.2 (.kind k) = stock freq cs (.kind k)) ∧
    (∀ c ∈ L,c.unit ∈ [1,2,4,8] ∧ c.recent ≤ 1)

theorem addCompatible (p y h : ℕ) (freq : Code → ℕ) (c : Code) (cs : List Code)
    {i : ℕ} (bound : i ∈ range (freq c+1)) (hc : c ∈ ten)
    (x : Summary8) (L : List PoolBlock) (ok : Compatible freq cs x L) :
    Compatible freq (c::cs) (i • (feature c,feature c)+x)
      (remGroup (groupOf p y h freq c) i::L) := by
  refine ⟨.add bound ok.1,?_,?_⟩
  · intro k
    have a := ok.2.1 k
    have b := mem_range.mp bound
    simp only [poolCounts,List.map_cons,List.sum_cons,stock,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Prod.snd_add,Prod.smul_snd,remGroup,groupOf,feature] at a ⊢
    split <;> simp_all only [mul_zero,mul_one] <;> omega
  intro b hb
  rcases List.mem_cons.mp hb with rfl|e
  · have H : ∀ c ∈ ten,c.2.2.1 ∈ [1,2,4,8] ∧ c.2.2.2 ≤ 1 := by decide +kernel
    exact H _ hc
  exact ok.2.2 b e

theorem mapCodes (p y h : ℕ) (freq : Code → ℕ) (cs : List Code)
    (sub : ∀ c ∈ cs,c ∈ ten)
    (F : Summary8 → ℚ) (G : ℕ → List PoolBlock → ℚ)
    (agree : ∀ x L, Compatible freq cs x L → F x = G (position p y h x.1) L) :
    binSum (cs.map fun c => (freq c,unpack c)) F =
      jointSweep (cs.map (groupOf p y h freq)) G := by
  induction cs generalizing F G with
  | nil =>
    have e := agree 0 [] ⟨.zero,by simp [poolCounts,stock],by simp⟩
    simpa [binSum,jointSweep,position] using e
  | cons c cs ih =>
    simp only [List.map_cons,binSum,unpack,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    apply congrArg (((freq c).choose i:ℚ) * ·)
    apply congrArg ((c.1:ℚ)^i * ·)
    apply ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
    intro x L ok
    have eq : position p y h (i • (feature c,feature c)+x : Summary8).1 =
        (groupOf p y h freq c).lane*i + position p y h x.1 := by
      simp [position,groupOf]
      ring
    exact (agree _ _ (addCompatible p y h freq c cs hi (sub c (by simp)) x L ok)).trans
      (by rw [eq])

#print axioms mapCodes
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
