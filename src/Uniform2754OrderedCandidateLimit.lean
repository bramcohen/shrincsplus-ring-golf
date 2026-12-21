import Uniform2754OrderedClassLimit
import Uniform2754OrderedNumerators

namespace Uniform2754.PriceBridge.OrderedClass
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset
noncomputable section

variable (S : Fin 3 → Finset _root_.Alias29.Digest.Ticket)
def quoteLimit := limit (fun k => OrderedViews.ceiling (S k) k)

/-- A comparison on integer numerators sufficient for the positive-weight rows. -/
def Within (k : Fin 3) (j mv e : ℕ) (c : ℕ) :=
  (c : ℚ) * scale k j e ≤ allowance k j mv e * OrderedViews.denominator (e+1)

theorem bounded (k : Fin 3) (h : OrderedViews.Covers k (S k)) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44)
    (ok : ∀ c ∈ OrderedViews.listOf (S k) k j m.val e, Within k j m.val e c)
    (x : _root_.Alias29.Digest.Ticket) :
    OrderedViews.charge k e j m hi x ≤ quoteLimit S k j m.val e := by
  unfold quoteLimit limit
  split
  · exact OrderedViews.uniform k h j m e hi x
  · rename_i nz
    obtain ⟨c,mem,eq⟩ := OrderedViews.member k h j m e hi x
    rw [eq]
    have pos : 0 < (OrderedViews.denominator (e+1) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_div_iff₀ pos (lt_of_le_of_ne (scale_nn k j e) (Ne.symm nz))).mpr (ok c mem)

theorem classComparison (k : Fin 3) (j mv e f : ℕ) (m : Fin 9)
    (hm : m.val = mv) (a : Link.Cell k e j m) (b : Link.Cell k f j m)
    (eq : index j e = index j f) :
    Link.cellWeight k e j * (Load.unitCap k * quoteLimit S k j mv e) * (1025*1024) ≤
      ((EndTable.endTicks k.val (f+1) j m.val - 1 : ℕ) : ℚ) :=
  cross (fun k => OrderedViews.ceiling (S k) k) _ _ _ _ _ _ hm a b eq

#print axioms classComparison
#print axioms bounded
end
end Uniform2754.PriceBridge.OrderedClass
