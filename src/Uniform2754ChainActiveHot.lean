import Uniform2754ChainActiveRole
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local instance] kindFinite

variable {J : Type} [Fintype J] [DecidableEq J]

theorem basisEq {u b : ℕ} {s : J → Kind} {x : J} {f : Profile} {sw sh : Bool} {d : Fin 4}
    (eq : ∀ j r, unitCost sw sh d (s j) r = unitCost false false 0 (s j) r *
      (if j=x then f else role 0) r.shape.first) :
    ints u b s sw sh d = basisGrid u b s x f := by
  have p (j : J) (r : Paired.Choice) (y : Kind) (S : Finset ℕ) :
      scalar sw sh d S (s j) y r =
        scalar false false 0 S (s j) y r * (if j=x then f else role 0) r.shape.first := by
    simp only [scalar,eq];split <;> simp [mul_assoc]
  funext S a c j
  simp only [ints,basisGrid,entries,p]

def Unique (s : J → Kind) (x : J) (c : Kind) := ∀ j, s j = c ↔ j = x

theorem hot {u b : ℕ} {s : J → Kind} {x : J}
    (hx : Unique s x .fresh) (d : Fin 4) :
    ints u b s false true d = basisGrid u b s x (spike d) := by
  apply basisEq
  intro j r
  by_cases e : j=x
  · simp [e,(hx x).mpr rfl,unitCost,extra]
  have h := mt (hx j).mp e
  cases z : s j <;> simp [e,z,role,unitCost,extra] at h ⊢

theorem warm {u b : ℕ} {s : J → Kind} {x : J}
    (hx : Unique s x .older) (d : Fin 4) :
    ints u b s true false d = basisGrid u b s x (role 1) := by
  apply basisEq
  intro j r
  by_cases e : j=x
  · simp [e,(hx x).mpr rfl,unitCost,extra,role]
  have h := mt (hx j).mp e
  cases z : s j <;> simp [e,z,role,unitCost,extra] at h ⊢

theorem plain {u b : ℕ} {s : J → Kind} (d : Fin 4) :
    ints u b s false false d = ints u b s false false 0 := by
  have e (c : Kind) (r : Paired.Choice) :
      unitCost false false d c r = unitCost false false 0 c r := by
    cases c <;> simp [unitCost,extra]
  funext S a c j
  simp only [ints,scalar,e]

#print axioms hot
#print axioms warm
end
end Uniform2754.ChainActive
