import Uniform2754IncompletePrefixSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {s : Finset Spot} {a : Fin q} {T : Finset (Fin q)}

def choices (T : Finset (Fin q)) (s : Finset Spot) :=
  univ.filter fun b : ↥s ↪ Fin q => ∀ x, b x ∈ T

def fee (p : Fin q → Spot → ℚ) (b : ↥s ↪ Fin q) := ∏ z, p (b z) z.val

def skip (s : Finset Spot) (z : Spot) : ↥(s.erase z) ↪ ↥s :=
  ⟨fun y => ⟨y.val,(mem_erase.mp y.property).2⟩,
    fun _ _ e => Subtype.ext (congrArg (fun x : ↥s => x.val) e)⟩

theorem dropFee (p : Fin q → Spot → ℚ) (b : ↥s ↪ Fin q) (z : ↥s) :
    fee p b = p (b z) z.val * fee p ((skip s z.val).trans b) := by
  have cover : univ.erase z = univ.map (skip s z.val) := by
    ext x
    constructor
    · intro h
      exact mem_map.mpr ⟨⟨x.val,mem_erase.mpr ⟨fun e => (mem_erase.mp h).1 (Subtype.ext e),
        x.property⟩⟩,mem_univ _,rfl⟩
    intro h
    obtain ⟨y,_,rfl⟩ := mem_map.mp h
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp y.property).1 (congrArg Subtype.val e),mem_univ _⟩
  unfold fee
  rw [←mul_prod_erase _ _ (mem_univ z),cover,prod_map]
  rfl

theorem dropChoice {b : ↥s ↪ Fin q} (m : b ∈ choices T s) (z : ↥s) (hit : b z = a) :
    (skip s z.val).trans b ∈ choices (T.erase a) (s.erase z.val) := by
  refine mem_filter.mpr ⟨mem_univ _,fun y => mem_erase.mpr ⟨?_,(mem_filter.mp m).2 _⟩⟩
  intro e
  exact (mem_erase.mp y.property).1 (congrArg Subtype.val (b.injective (e.trans hit.symm)))

#print axioms dropFee
#print axioms dropChoice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
