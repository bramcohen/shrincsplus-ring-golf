import Uniform2752InteriorBandSiteF

/-! Repetitions before three donor blocks exist. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def flagClass (b f : Nat) :=
  if b = 0 then 0 else if b = 1 then f%2 else if b = 2 then f%4 else f

theorem classActive (b f i : Nat) :
    Cache.active b (flagClass b f) i = Cache.active b f i := by
  rw [Cache.active_eq,Cache.active_eq]
  unfold Cache.enabled flagClass
  by_cases h : i < b
  · by_cases k : b ≤ 2
    · have casesBI : (b = 1 ∧ i = 0) ∨ (b = 2 ∧ i = 0) ∨ (b = 2 ∧ i = 1) := by omega
      rcases casesBI with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp
      omega
    · simp only [if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),if_neg (show b ≠ 2 by omega)]
  · simp [h]

theorem classScalar (T : Tables) (v : Cache.Donors) (s b f : Nat) :
    Cache.scalar T v s b (flagClass b f) = Cache.scalar T v s b f := by
  simp only [Cache.scalar,Cache.smallTake,Cache.smallShort,Cache.smallLong,classActive]

theorem classSite_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (s b f : Nat)
    (h : b ≤ 2 → s < 46) :
    siteF K I T v s b (flagClass b f) = siteT K I T v s b f false := by
  rw [← siteF_eq]
  by_cases e : b ≤ 2
  · simp only [siteF,h e,if_true,classScalar]
  · simp only [flagClass,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),
      if_neg (show b ≠ 2 by omega)]

def rowFlags (b : Nat) :=
  if b = 0 then [0,0,0,0,0,0,0,0]
  else if b = 1 then [0,1,0,1,0,1,0,1]
  else if b = 2 then [0,1,2,3,0,1,2,3]
  else [0,1,2,3,4,5,6,7]

theorem rowFlags_eq (b : Nat) : rowFlags b = (List.range 8).map (flagClass b) := by
  by_cases h : b ≤ 2
  · have e : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  · have e : flagClass b = id := by
      funext f
      simp only [flagClass,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),
        if_neg (show b ≠ 2 by omega),id_eq]
    rw [e,List.map_id]
    simp only [rowFlags,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),
      if_neg (show b ≠ 2 by omega)]
    rfl

#print axioms classSite_eq
#print axioms rowFlags_eq
end Uniform2752InteriorBandRates
