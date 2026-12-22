import Uniform2754OrderedCountSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

open CarrierSupply

def reachable (n : ℕ) (p : Census) (σ : CarrierAccept.Shape) :=
  shapeValid σ ∧ σ.2.2.1 = p.centers ∧
  σ.1+σ.2.1+σ.2.2.2.1+p.a ≤ n ∧ σ.2.2.2.2.2 ≤ p.b+p.c+p.d

theorem blockPossible {w : Rolling.Block} {j l : ℕ} {last : Bool}
    (v : w.valid) (ok : Rolling.admissible w p j l) (small : (changed last w p j l).load ≤ n) :
    reachable n p (shapeOf w) := by
  refine ⟨⟨v.1,v.2.1,v.2.2.1⟩,ok.1.symm,?_,?_⟩
  · have e := v.2.1
    change w.k+w.fresh+w.marks+p.a ≤ n
    unfold Census.load changed at small
    cases last <;> simp only [Bool.false_eq_true,if_true,if_false] at small <;> omega
  · change w.returns ≤ p.b+p.c+p.d
    unfold Rolling.admissible at ok
    omega

theorem binPossible {B : Bin n} (av : B.available g q f d M z) :
    reachable n B.P (shapeOf (binBlock g d B)) := by
  obtain ⟨v,ok,eq,_⟩ := chartLaw av
  have small := loadLe z
  rw [←eq] at small
  exact blockPossible (w:=(chart g d B).w) v ok small

def candidates (n : ℕ) (p : Census) : List CarrierAccept.Shape :=
  (List.range (n+1)).flatMap fun k =>
  (List.range (n-k+1)).flatMap fun a =>
  (List.range (n-(k+a+p.a)+1)).flatMap fun m =>
  (List.range (m+1)).flatMap fun e =>
  (List.range (min m (p.b+p.c+p.d)+1)).map fun l => (k,a,p.centers,m,e,l)

theorem listed (ok : reachable n p σ) : σ ∈ candidates n p := by
  obtain ⟨k,a,i,m,e,l⟩ := σ
  simp only [reachable,shapeValid] at ok
  obtain ⟨⟨_,he,hl⟩,rfl,small,ret⟩ := ok
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩⟩

#print axioms listed
#print axioms binPossible
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
