import Uniform2754ChainBinsLookup
import Uniform2754ChainActiveRole
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

def bits (m : ℕ) : Finset ℕ := ({1,2,3} : Finset ℕ).filter fun i => m.testBit i

def passBit (m i : ℕ) (r : Run) : ℕ :=
  if m.testBit i then (if (r.atSlot i).central then 0 else 1) else 1

def pass (m : ℕ) (r : Run) := passBit m 1 r * (passBit m 2 r * passBit m 3 r)

theorem passEq (m : ℕ) (r : Run) :
    (∏ i ∈ bits m, if (r.atSlot i).central then (0:ℕ) else 1) = pass m r := by
  rw [bits,Finset.prod_filter]
  simp [pass,passBit]

def maskedOne (b r m : ℕ) (t : Quad) (c y : Kind) (x : Paired.Choice) :=
  if x.shape = .dark then 0 else if output x = y then
    quick b x.run t * (pass m x.run * unitCost false false 0 c x * Uniform2754.ChainActive.role r x.shape.first) else 0

def masked (u b r m : ℕ) (t : Quad) (c y : Kind) : ℕ :=
  ((choices u b c).map (maskedOne b r m t c y)).sum

theorem maskedEq (u b r m : ℕ) (t : Quad) (c y : Kind)
    (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) (bits m) y t = masked u b r m t c y := by
  have e (L : List Paired.Choice) (f : Paired.Choice → ℕ) :
      (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    change ((List.finRange L.length).map (f ∘ L.get)).sum = _
    rw [←List.map_map,List.map_get_finRange]
  let L := choices u b c
  let f := maskedOne b r m t c y
  have off : (∑ j : {j : Fin L.length // ¬(L.get j).shape ≠ .dark}, f (L.get j.val)) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_pos (not_not.mp j.property)
  rw [masked,←e,←Fintype.sum_subtype_add_sum_subtype
    (fun j => ((choices u b c).get j).shape ≠ .dark),off,add_zero]
  unfold Uniform2754.ChainActive.entries
  apply sum_congr rfl
  intro j _
  unfold move maskedOne Uniform2754.ChainActive.scalar
  rw [if_neg j.property,show channel = asMask from rfl,quickEq _ _ _ ht,passEq]
  split <;> simp

theorem ordinaryEq (u b m : ℕ) (t : Quad) (c y : Kind)
    (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    (∑ k : Options u b c,
      Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t *
        Uniform2754.ChainActive.scalar false false 0 (bits m) c y (move k)) = masked u b 0 m t c y := by
  rw [←maskedEq _ _ _ _ _ _ _ ht]
  simp [Uniform2754.ChainActive.entries,Uniform2754.ChainActive.role]

#print axioms maskedEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
