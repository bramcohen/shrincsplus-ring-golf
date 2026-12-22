import Uniform2754LightFiniteBill

/-! UNTESTED. Check at most seven blocks of 24 factors. At stage seven
no base data is needed, even when the probe has arbitrary padding. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
set_option maxHeartbeats 2400000

namespace FittedLoad

def probeMatches (F : FittedLoad) (r : Fin 3 → ℕ → Menu) (b : ℕ) (i : Fin 3) : Bool :=
  if b = 7 then true else
    (List.range (6-b+1)).all fun n =>
      (List.range 6).all fun g =>
        (List.range 4).all fun j => F.base i n g j == r i n g j

theorem bill_eq_of_probe (F : FittedLoad) (r : Fin 3 → ℕ → Menu)
    (t : Fin 28) (b : ℕ) (i : Fin 3) (ok : F.probeMatches r b i = true) :
    (F.inputs t).bill t b i.val =
      (({ F with base := r } : FittedLoad).inputs t).bill t b i.val := by
  apply bill_eq_of_finite
  intro hb n hn g hg j hj
  simp only [probeMatches, if_neg hb, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  exact ok n (Nat.lt_succ_of_le hn) g hg j hj

#print axioms bill_eq_of_probe
/-- One root comparison at each width covers every earlier menu prefix. -/
theorem total_eq_of_probe (F : FittedLoad) (r : Fin 3 → ℕ → Menu) (t : Fin 28)
    (ok : ∀ i, F.probeMatches r 0 i = true) :
    (F.inputs t).total t = (({ F with base := r } : FittedLoad).inputs t).total t := by
  unfold TicketInputs.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  let i : Fin 3 := ⟨k%3, Nat.mod_lt k (by decide)⟩
  have all := ok i
  simp only [probeMatches, if_neg (by decide : (0:ℕ) ≠ 7), Nat.sub_zero,
    List.all_eq_true, List.mem_range, beq_iff_eq] at all
  have eq := bill_eq_of_finite F r t (k/3) i
    (fun _ n hn => all n (by omega))
  exact congrArg Prod.snd eq

#print axioms total_eq_of_probe
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
