import Uniform2754ChainRepairExactPass
import Uniform2754ChainRepairMobius
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths

def missesAll (j : Fin 11) (x : Word4) (z : Run) (S : Set4) :=
  avg (fun d : Rank8 j => Masks.ind (S ⊆ stripMask x (vec j.val d) z univ))

theorem failIff (x y : Word4) (z : Run) (S M : Set4) :
    S ⊆ stripMask x y z M ↔ S ⊆ M ∧ S ⊆ stripMask x y z univ := by
  constructor
  · intro a
    exact ⟨fun i b => (mem_filter.mp (a b)).1,
      fun i b => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a b)).2⟩⟩
  rintro ⟨h,w⟩ i b
  exact mem_filter.mpr ⟨h b,(mem_filter.mp (w b)).2⟩

def packet (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (z : Run) :=
  directMass z 1 * missesAll j x z S

def coefficient (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (b : Bool) :=
  ∑ z∈(lane fresh).toFinset, if (z.atSlot 3).live=b then packet j x fresh S z else 0

def pairStep (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (g : ℕ → ℚ) :=
  fun k => coefficient j x fresh S false * g k + coefficient j x fresh S true * g (k+1)

theorem applyBasis (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (g : ℕ → ℚ) :
    applyOne j x fresh (basis S g)=basis S (pairStep j x fresh S g) := by
  funext k M
  change _ = if S⊆M then pairStep j x fresh S g k else 0
  by_cases h : S⊆M
  · rw [if_pos h,pairStep,coefficient,coefficient,sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    have law (d : Rank8 j) :
        basis S g (k+liveBit z) (stripMask x (vec j.val d) z M) =
          g (k+liveBit z) * Masks.ind (S⊆stripMask x (vec j.val d) z univ) := by
      simp only [basis,failIff x _ z S M,h,true_and,Masks.ind,mul_ite,mul_one,mul_zero]
    simp only [law,Return.avgMultiple,packet,missesAll]
    cases e : (z.atSlot 3).live <;> simp [liveBit,e] <;> ring
  rw [if_neg h]
  apply sum_eq_zero
  intro z _
  have law (d : Rank8 j) : basis S g (k+liveBit z) (stripMask x (vec j.val d) z M) = 0 :=
    if_neg (fun m => h ((failIff _ _ _ _ _).mp m).1)
  simp only [law,avg,sum_const_zero,zero_div,mul_zero]
#print axioms applyBasis
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

