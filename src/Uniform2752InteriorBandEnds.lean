import Uniform2752InteriorBandProgram

/-! Physical count support. The first block uses rows 0 through
28 because its compression threshold 29 is never reached. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Boundary

def centers (b : ℕ) : ℕ := if b = 0 then 29 else if b = 1 then 7 else 4
def index (b c : ℕ) := min c (centers b)
def scale (b c : ℕ) : ℚ := 16^(c - centers b)
def width (b : ℕ) := min 28 (centers b) + 1

theorem sizes : width 0 = 29 ∧ width 1 = 8 ∧ ∀ b, 2 ≤ b → width b = 5 := by
  refine ⟨rfl,rfl,fun b h => ?_⟩
  simp [width,centers,show b ≠ 0 by omega,show b ≠ 1 by omega]

theorem row_lt {c b n : ℕ} (hc : c ≤ 28) (rows : width b ≤ n) : index b c < n := by
  unfold width at rows
  unfold index
  omega

def MixRows (blocks : List BlockIn) : Prop :=
  ∀ b, ∀ B ∈ blocks[b]?, B.first = true → ∀ fi ∈ B.flags,
    width (10-b) ≤ fi.mix.length

theorem mix_exists {blocks : List BlockIn} (rows : MixRows blocks)
    {b c : ℕ} {B : BlockIn} {fi : FlagIn}
    (hb : B ∈ blocks[b]?) (first : B.first = true) (hf : fi ∈ B.flags) (hc : c ≤ 28) :
    ∃ row, fi.mix[index (10-b) c]? = some row := by
  have lt := row_lt hc (rows b B hb first fi hf)
  exact ⟨_,List.getElem?_eq_getElem lt⟩

def binomial (u q c : ℕ) := Nat.choose q c * (u-1)^(q-c)

structure Initial (u q : ℕ) (initial : List ℕ) : Prop where
  length : initial.length = 29
  exactWeight : ∀ c ≤ 28, initial.getD c 0 = binomial u q c

structure Terminal (v : Vec) (guard : ℕ → ℚ) : Prop where
  length : width 11 ≤ v.length
  full : ∀ c ≤ 12, guard c * 2^200 ≤ scale 11 c * (qat (qvec v) (index 11 c)).1
  marked : ∀ c ≤ 12, (qat (qvec v) (index 11 c)).2 = 0

structure Ends (u q : ℕ) (p : Inputs) (guard : ℕ → ℕ → ℚ) : Prop where
  blocks : p.blocks.length = 11
  rows : MixRows p.blocks
  initial : Initial u q p.initial
  T0 : Terminal p.T0 (guard 0)
  T4 : Terminal p.T4 (guard 4)

#print axioms mix_exists
end Boundary
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
