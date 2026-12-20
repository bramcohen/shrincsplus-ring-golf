import Uniform2754HighSourceOrderedEventOrdWordBounds
import Uniform2754HighSourceOrderedEventOrdWordReach
import Uniform2754HighSourceOrderedEventOrdForestBack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000
local notation "Z" => Forest.Off

variable (w : ℕ → Bool)

theorem root_val (t : ℕ) : (Forest.eps w t).val = root (w (t-1)) := by
  unfold Forest.eps root
  cases w (t-1) <;> decide

theorem root_iff (t : ℕ) (x : Z) : x = Forest.eps w t ↔ x.val = root (w (t-1)) := by
  rw [← root_val]
  exact ⟨congrArg _, fun hv => ZMod.val_injective 2049 hv⟩

theorem side_iff (t : ℕ) (x : Z) : side (w (t-1)) x.val = true ↔
    x = Forest.eps w t + 1025 ∨ x = Forest.eps w t + 1024 := by
  rw [side,← root_val,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,or_comm]
  have aux (n : ℕ) : x.val = ((Forest.eps w t).val + n)%2049 ↔
      x = Forest.eps w t + n := by
    rw [← ZMod.val_natCast (n := 2049), Nat.cast_add,ZMod.natCast_zmod_val]
    exact ⟨fun hv => ZMod.val_injective 2049 hv,congrArg _⟩
  simpa using or_congr (aux 1025) (aux 1024)

theorem child_val (t : ℕ) (x : Z) (j : ℕ) :
    (Forest.kidsd w x t j).val = child (w t) x.val j := by
  unfold child Forest.kidsd
  have h1 : (w t).toNat ≤ 2*x.val+j+2049 := by cases w t <;> simp
  rw [← ZMod.val_natCast (n := 2049),Nat.cast_sub h1]
  push_cast
  simp [show (2049:Z) = 0 by decide]

theorem par0_val (t : ℕ) (x : Z) :
    (Forest.par0 w t x).val = par (w (t-1)) x.val 0 := by
  unfold par Forest.par0
  rw [← ZMod.val_natCast (n := 2049)]
  push_cast
  simp [show (2049:Z) = 0 by decide]

theorem par1_val (t : ℕ) (x : Z) :
    (Forest.par1 w t x).val = par (w (t-1)) x.val 1 := by
  unfold par Forest.par1
  rw [← ZMod.val_natCast (n := 2049),Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ x.val+(w (t-1)).toNat+2049)]
  push_cast
  simp [show (2049:Z) = 0 by decide]


def Rates (u : Data) (p : Forest.FPar) : Prop :=
  ∀ {t : ℕ}, t < 46 →
    (0 ≤ Forest.pp p t ∧ Forest.pp p t ≤ 1 ∧ Forest.pp p t ≤ scaled (u.pp t)) ∧
    (8 ≤ t → 1 + Forest.aa p t ≤ scaled (u.hit t) ∧
              1 + Forest.bb p t ≤ scaled (u.partner t))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
