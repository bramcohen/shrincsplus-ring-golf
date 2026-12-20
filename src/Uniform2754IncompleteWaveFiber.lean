import Uniform2754IncompleteWaveDigits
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

theorem ceiling512 {m : ℕ} (lo : 9 ≤ m) :
    (ceiling (2^m) : ℚ) / 2^m ≤ 1 / 512 := by
  have low : 512 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have cap : ceiling (2^m) * 512 ≤ 2^m := by
    unfold ceiling
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast cap

def fiberRole (a : Role) (bs : List Bool) {m : ℕ} (u : Bits m) :=
  appendBits a (List.ofFn u ++ bs)

def fiberMenu (a : Role) (bs : List Bool) (z m t : ℕ) (v : Role) :=
  ∃ u ∈ fiber z m t, v = fiberRole a bs u

theorem fiberPrice (a : Role) (w : Role) (z m t : ℕ) (lo : 9 ≤ m) :
    MassBound (fiberMenu a w.bits z m t) (roleMass a * (1/512) * roleMass w) := by
  let p := roleMass a * (1/2^m) * roleMass w
  have eq (u : Bits m) : roleMass (fiberRole a w.bits u) = p := by
    simp only [fiberRole,roleMass,appendBits,List.length_append,List.length_ofFn,p,pow_add]
    ring
  have h : MassBound (fiberMenu a w.bits z m t) (∑ _ ∈ fiber z m t, p) := by
    apply massCases (fiber z m t) (fun _ => p) (fun u v => v = fiberRole a w.bits u)
      (fun _ m => m)
    intro u _ D mem
    let _ : DecidableEq Role := Classical.typeDecidableEq _
    have sub : D ⊆ {fiberRole a w.bits u} := fun v hv => mem_singleton.mpr (mem v hv)
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      by unfold roleMass; positivity)) ?_
    rw [sum_singleton,eq]
  intro D mem
  refine le_trans (h D mem) ?_
  rw [sum_const,nsmul_eq_mul]
  have le : ((fiber z m t).card : ℚ) / 2^m ≤ 1/512 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (ceiling512 lo)
    exact_mod_cast fiberCap z m t
  unfold p
  rw [←mul_assoc,mul_left_comm,←mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by unfold roleMass; positivity))
    (by unfold roleMass; positivity)

#print axioms fiberPrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
