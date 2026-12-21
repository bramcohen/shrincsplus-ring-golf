import Uniform2754OrderedContinuingPacket
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

theorem recover {a w : Path} (length : l ≤ 10)
    (start : a.site d = w.site d) (last : a.site (d+l) = w.site (d+l)) :
    Reentry.read a d l = Reentry.read w d l := by
  apply Reentry.faithful
  have endEq := congrArg Fin.val last
  rw [Reentry.position,Reentry.position,start] at endEq
  have lim : 2^l ≤ 1024 := Nat.pow_le_pow_right (by decide) length
  have a1 := Reentry.small l (Reentry.read a d l)
  have a2 := Reentry.small l (Reentry.read w d l)
  omega

theorem survivors {X : Type} (a : X → Path) {U V : Finset X} {M : ℚ}
    (sparse : Sparse a blank U d M) (sub : V ⊆ U)
    (start : ∀ i ∈ V, ∀ j ∈ V, (a i).site d = (a j).site d)
    (last : ∀ i ∈ V, ∀ j ∈ V, (a i).site (d+l) = (a j).site (d+l))
    (short : l ≤ 10) (hi : d+l ≤ 44) :
    Sparse a blank V (d+l) (M / 2^l) := by
  intro S ss same
  rw [le_div_iff₀ (by positivity),mul_assoc,←pow_add,show 44-(d+l)+l=44-d by omega]
  apply sparse S (ss.trans sub)
  intro i h j u
  refine ⟨rfl,fun t lo top => ?_⟩
  by_cases before : t < d+l
  · have eq := recover short (start i (ss h) j (ss u)) (last i (ss h) j (ss u))
    simpa only [Reentry.read,show d+(t-d)=t by omega] using
      congrFun eq (⟨t-d,by omega⟩ : Fin l)
  exact (same i h j u).2 t (by omega) top
#print axioms survivors
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
