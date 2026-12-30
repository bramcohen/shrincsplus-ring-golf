import Uniform2752InteriorBandFlagCharge
import Uniform2752InteriorBandRounding
import Uniform2752InteriorBandSiteF

/-! Shared rounding and transport across eight flag values. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
open Word
set_option autoImplicit false

def flagRational (I : Inputs) (s : Nat) :=
  let a := radd (basic I.u I.q s) (((if s ≥ 11 then I.e else 0) +
    (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) + 0),1)
  if I.j + 10 ≤ s ∧ s ≤ I.j + 19 then radd a (I.direct.getD (s-I.j) (0,1)) else a

def flagData (I : Inputs) (T : Tables) (v : Cache.Donors) (s b : Nat) :=
  let a := flagRational I s
  join (shared (roundingBias a.1 a.2)) (if s < 10 then shared 0 else combined T v s b)

theorem flagData_ok (I : Inputs) (T : Tables) (v : Cache.Donors) (s b : Nat) :
    Valid (flagData I T v s b) (fun f => roundingBias (flagRational I s).1 (flagRational I s).2 +
      if s < 10 then 0 else Cache.scalar T v s b f) := by
  by_cases h : s < 10
  · simp only [flagData,h,if_true]
    exact (shared_ok _).join_ok (shared_ok 0)
  · simp only [flagData,h,if_false]
    exact (shared_ok _).join_ok (combined_ok T v s b)

def flagSite (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (s b f : Nat) :=
  if (basic I.u I.q s).1 = 0 then 0
  else if K.u = 32 ∧ K.alpha = 33554432 ∧ s < 46 ∧ f < 8 ∧ 0 < (flagRational I s).2 ∧
      (flagData I T v s b).2 < radix then
    Nat.shiftRight (read (flagData I T v s b).1 f) 20
  else siteF K I T v s b f

theorem flagSite_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (s b f : Nat) :
    flagSite K I T v s b f = siteF K I T v s b f := by
  unfold flagSite
  split
  · rename_i h
    simp only [siteF,h,if_true]
  · rename_i h
    split
    · rename_i e
      obtain ⟨u,a,hs,hf,hy,lim⟩ := e
      rw [(flagData_ok I T v s b).extract lim f hf]
      exact (shift_round (flagRational I s).1 (if s < 10 then 0 else Cache.scalar T v s b f)
        (flagRational I s).2 hy).trans (by simp only [siteF,h,if_false,hs,if_true,u,a,flagRational])
    · rfl

#print axioms flagSite_eq
end Uniform2752InteriorBandRates
