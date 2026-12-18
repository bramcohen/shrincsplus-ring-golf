import Uniform2754ChainBinsDecode
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
open _root_.Alias29.Radix
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 50000

def bundleRole (c : Kind) (i : ℕ) : ℕ :=
  if c=.center then 0 else match i/8 with
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 6
  | _ => 0

def bundleMask (i : ℕ) := 2*(i%8)
def bundleCount (c : Kind) := if c=.center then 8 else 40

def slotUnits (i : ℕ) (c : Kind) (x : Paired.Choice) (y : Kind) : ℕ :=
  if x.shape = .dark then 0 else if output x = y then
    pass (bundleMask i) x.run * unitCost false false 0 c x *
      Uniform2754.ChainActive.role (bundleRole c i) x.shape.first else 0

def factors (c : Kind) (x : Paired.Choice) : ℕ → ℕ
  | 0 => 0
  | i+1 => factors c x i + three (slotUnits i c x) * (2^72)^i

def bundled (u b : ℕ) (t : Quad) (c : Kind) :=
  ((choices u b c).map fun x => quick b x.run t * factors c x (bundleCount c)).sum

theorem factorsEq (c : Kind) (x : Paired.Choice) (n : ℕ) :
    factors c x n = _root_.Alias29.Radix.encode (2^72) n (fun i => three (slotUnits i c x)) := by
  unfold _root_.Alias29.Radix.encode
  induction n with
  | zero => simp [factors]
  | succ i ih => rw [factors,ih,sum_range_succ]

theorem termEq (b : ℕ) (t : Quad) (i : ℕ) (c : Kind) (x : Paired.Choice) (y : Kind) :
    maskedOne b (bundleRole c i) (bundleMask i) t c y x = quick b x.run t * slotUnits i c x y := by
  unfold maskedOne slotUnits
  split_ifs <;> simp

theorem bundleEq (u b : ℕ) (t : Quad) (c : Kind) :
    bundled u b t c = _root_.Alias29.Radix.encode (2^72) (bundleCount c)
      (fun i => three (masked u b (bundleRole c i) (bundleMask i) t c)) := by
  unfold bundled three masked _root_.Alias29.Radix.encode
  induction choices u b c with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,factorsEq,_root_.Alias29.Radix.encode,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [three,termEq]
    ring

theorem threeSmall (u b r m : ℕ) (t : Quad) (c : Kind)
    (hc : c = .center ∨ c = .free) (ht : ∀ i, t i ≤ Paths.cap b+1) :
    three (masked u b r m t c) < 2^72 := by
  unfold three
  simp only [←maskedEq _ _ _ _ _ _ _ ht]
  have a := entrySmall u b r (bits m) t c .one hc
  have b' := entrySmall u b r (bits m) t c .two hc
  have d := entrySmall u b r (bits m) t c .center hc
  omega

def field72 (x i : ℕ) := (x >>> (72*i)) % 2^72
theorem fieldEq (u b : ℕ) (t : Quad) (c : Kind)
    (hc : c = .center ∨ c = .free) (ht : ∀ i, t i ≤ Paths.cap b+1)
    (i : ℕ) (hi : i < bundleCount c) :
    field72 (bundled u b t c) i = three (masked u b (bundleRole c i) (bundleMask i) t c) := by
  rw [field72,Nat.shiftRight_eq_div_pow,pow_mul,bundleEq,←_root_.Alias29.Radix.field]
  exact _root_.Alias29.Radix.extract _ (by decide) _ _ (fun _ _ => threeSmall _ _ _ _ _ _ hc ht) i hi

#print axioms fieldEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
