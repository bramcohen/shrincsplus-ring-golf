import Uniform2752InteriorBandPhysicalStep

/-! Pool uncompressed incoming counts after multiplying each
successor by its own scale ratio. The same pool pays either side
and their sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000


open Bands.Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

def counts (b c : ℕ) := (range 29).filter fun n => index b n = c

def pool (row : PhysicalRow) : PhysicalRow := fun b f d c j m =>
  ⟨∑ n ∈ counts b c, (row b f d n j m).left, ∑ n ∈ counts b c, (row b f d n j m).right⟩

def pooled (S : Finset ℕ) (u : ℕ → Allowance) : Allowance :=
  ⟨∑ n ∈ S, (u n).left, ∑ n ∈ S, (u n).right, ∑ n ∈ S, (u n).tail⟩

variable {row : PhysicalRow} {b f d c j : ℕ} {m : Bool}

theorem pool_contains (hc : c ≤ 28)
    (pos : ∀ n ∈ counts b (index b c),
      0 ≤ (row b f d n j m).left ∧ 0 ≤ (row b f d n j m).right) :
    (row b f d c j m).Below (pool row b f d (index b c) j m) := by
  have mem : c ∈ counts b (index b c) := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  exact ⟨single_le_sum (fun n hn => (pos n hn).1) mem,
    single_le_sum (fun n hn => (pos n hn).2) mem⟩

theorem pool_fits (u : ℕ → Allowance)
    (paid : ∀ n ∈ counts b c, Fits (row b f d n j m) (u n)) :
    Fits (pool row b f d c j m) (pooled (counts b c) u) := by
  constructor
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).left)
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).right)
  · simpa only [sum_add_distrib] using sum_le_sum (fun n hn => (paid n hn).total)

variable {X : Type} [Fintype X] {phys : PhysicalRow}
    {p : Inputs} {a : ℕ → X → Address} {fi : FlagIn} {op : Op} {W : QFlags}

theorem side_ratio (side : X → Bool) (w : X → ℚ) (mark : X → Prop) (t : Bool) :
    sideCost a b side (fun x => w x / scale b c) mark j m t =
      ∑ x with bucket a b x = j ∧ decide (mark x) = m ∧ side x = t,
        w x * (scale (b+1) (a (b+1) x).count / scale b c) := by
  unfold sideCost
  exact sum_congr rfl fun x _ => by ring

def poolStep (hc : c ≤ 28) (stored : (d,op) ∈ (0,fi.plain)::fi.locals)
    (side : X → Bool) (w : X → ℚ) (mark : X → Prop) (nn : ∀ x, 0 ≤ w x)
    (pos : ∀ j m, ∀ n ∈ counts b (index b c),
      0 ≤ (row b fi.f d n j m).left ∧ 0 ≤ (row b fi.f d n j m).right)
    (bound : ∀ j m, (sidePair a b side (fun x => w x / scale b c) mark j m).Below
      (row b fi.f d c j m))
    (link : ∀ x, w x ≠ 0 → p.flagsAt (b+1) (a (b+1) x).change = W ∧
      (a (b+1) x).flag = (2*fi.f+(side x).toNat)%8) :
    PhysicalStep (pool row) p a b c fi op W (fun x => w x / scale b c) mark where
  mode := d
  stored := stored
  side := side
  nn x := div_nonneg (nn x) (by unfold scale; positivity)
  cost j m := by
    have le := pool_contains hc (pos j m)
    exact ⟨(bound j m).1.trans le.1,(bound j m).2.trans le.2⟩
  link x nz := link x (fun e => nz (by rw [e,zero_div]))

theorem scale_up (b c : ℕ) (x : ℚ) : x ≤ scale b c * (x / scale b c) := by
  have pos : 0 < scale b c := by unfold scale; positivity
  rw [mul_div_cancel₀ _ pos.ne']

#print axioms pool_contains
#print axioms pool_fits
#print axioms side_ratio
#print axioms scale_up
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
