import Uniform2754ChainRepairGapPacketStep
import Uniform2754ChainRepairGapPacketRelated

namespace Uniform2754.Packet.Spec
open Tape Polynomial
variable (t : Spec) (w : ℕ → ℕ)

def numeric : Ops (ℕ × ℕ) where
  zero := (0,0)
  one := (1,1)
  step a b j := (a.1+b.1, advance t.bits (t.bits*t.stride) t.mask a.2 b.2 (w j))

noncomputable def symbolic : Ops ℕ[X] where
  zero := 0
  one := 1
  step p q j := p + edge t.stride (w j) q

def Matches (v : ℕ × ℕ) (p : ℕ[X]) : Prop := t.Valid v.1 v.2 p

theorem preserves (hw : ∀ j, w j ≤ t.maxWeight) :
    Preserves t.Matches (t.numeric w) (t.symbolic w) where
  zero := Valid.zero
  one := Valid.one
  step := fun a b j => Valid.step a b (hw j)

variable {t w}

theorem next {xs ys : List (ℕ × ℕ)} {ps : List ℕ[X]} (c : Cut)
    (hw : ∀ j, w j ≤ t.maxWeight) (prev : Aligned t.Matches xs ps)
    (ok : (run (t.numeric w) c xs == ys) = true) :
    Aligned t.Matches ys (run (t.symbolic w) c ps) := by
  rw [← eq_of_beq ok]
  exact (t.preserves w hw).execute c prev

theorem finish {v : ℕ × ℕ} {ps : List ℕ[X]}
    (e : Aligned t.Matches [v] ps) (fit : v.1*(1+t.width*t.maxWeight)^t.degree < t.base)
    {k d : ℕ} (hk : k < t.stride) (hd : d ≤ t.degree) :
    Small.Packed.limb t.base v.2 (k+t.stride*d) =
      (takeAt 0 ps 0).coeff (k+t.stride*d) := by
  cases e with
  | cons a _ => exact Valid.upper a fit hk hd

#print axioms next
#print axioms finish
end Uniform2754.Packet.Spec
