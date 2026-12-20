import Uniform2754IncompleteWaveStrip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal

def stripRole (base d : ℕ) (w : Role) {N m : ℕ} (z : Fin N × Bits m) : Role :=
  ⟨d,((base+z.1.val : ℕ) : ℤ) % 2049,List.ofFn z.2 ++ w.bits⟩

def stripMenu (base N d m : ℕ) (w : Role) (a : Role) :=
  ∃ z ∈ strip base N m w.offset.toNat, a = stripRole base d w z

def stripPrice (N m : ℕ) : ℚ := (ceiling (N*2^m) : ℚ) / 2^m

theorem stripMass (base N d m : ℕ) (w : Role) :
    MassBound (stripMenu base N d m w) (stripPrice N m * roleMass w) := by
  let p := (1/2^m : ℚ) * roleMass w
  let T := strip base N m w.offset.toNat
  have eq (z : Fin N × Bits m) : roleMass (stripRole base d w z) = p := by
    simp only [stripRole,roleMass,List.length_append,List.length_ofFn,p,pow_add]
    ring
  have h : MassBound (stripMenu base N d m w) (∑ _ ∈ T, p) := by
    apply massCases T (fun _ => p) (fun z a => a = stripRole base d w z) (fun _ h => h)
    intro z _ D mem
    let _ : DecidableEq Role := Classical.typeDecidableEq _
    have sub : D ⊆ {stripRole base d w z} := fun a ha => mem_singleton.mpr (mem a ha)
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      by unfold roleMass; positivity)) ?_
    rw [sum_singleton,eq]
  intro D mem
  refine le_trans (h D mem) ?_
  rw [sum_const,nsmul_eq_mul]
  unfold stripPrice p
  rw [←mul_assoc,←mul_div_assoc,mul_one]
  apply mul_le_mul_of_nonneg_right _ (by unfold roleMass; positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast stripCap base N m w.offset.toNat

#print axioms stripMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
