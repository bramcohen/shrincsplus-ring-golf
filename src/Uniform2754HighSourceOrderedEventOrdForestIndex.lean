import Uniform2754HighSourceOrderedEventOrdForestRateCheck
import Uniform2754HighSourceOrderedEventOrdForestChecks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

theorem pp_r (t : ℕ) : (rows h).pp t = pRate t := by cases h <;> rfl
theorem aa_r (t : ℕ) : (rows h).hit t = aRate t := by cases h <;> rfl
theorem bb_r (t : ℕ) : (rows h).partner t = bRate t := by cases h <;> rfl
theorem kk_r (t : ℕ) : (rows h).kap t = kRate t := by cases h <;> rfl

theorem root_val (t : ℕ) : (Forest.eps b t).val = (rows h).root t := by
  unfold Forest.eps Rows.root
  cases b (t-1) <;> decide

theorem root_iff (t : ℕ) (x : Z) : x = Forest.eps b t ↔ x.val = (rows h).root t := by
  rw [← root_val]
  exact ⟨congrArg _, fun hv => ZMod.val_injective 2049 hv⟩

theorem side_iff (t : ℕ) (x : Z) : (rows h).side t x.val = true ↔
    x = Forest.eps b t + 1025 ∨ x = Forest.eps b t + 1024 := by
  rw [Rows.side,← root_val,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,or_comm]
  have aux (n : ℕ) : x.val = ((Forest.eps b t).val + n)%2049 ↔
      x = Forest.eps b t + n := by
    rw [← ZMod.val_natCast (n := 2049), Nat.cast_add,ZMod.natCast_zmod_val]
    exact ⟨fun hv => ZMod.val_injective 2049 hv,congrArg _⟩
  simpa using or_congr (aux 1025) (aux 1024)

theorem child_val (t : ℕ) (x : Z) (j : ℕ) :
    (Forest.kidsd b x t j).val = (rows h).child t x.val j := by
  unfold Rows.child Forest.kidsd
  have h1 : (b t).toNat ≤ 2*x.val+j+2049 := by cases b t <;> simp
  rw [← ZMod.val_natCast (n := 2049),Nat.cast_sub h1]
  push_cast
  simp [show (2049:Z) = 0 by decide]

theorem par0_val (t : ℕ) (x : Z) :
    (Forest.par0 b t x).val = (rows h).par t x.val 0 := by
  unfold Rows.par Forest.par0
  rw [← ZMod.val_natCast (n := 2049)]
  push_cast
  simp [show (2049:Z) = 0 by decide]

theorem par1_val (t : ℕ) (x : Z) :
    (Forest.par1 b t x).val = (rows h).par t x.val 1 := by
  unfold Rows.par Forest.par1
  rw [← ZMod.val_natCast (n := 2049),Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ x.val+(b (t-1)).toNat+2049)]
  push_cast
  simp [show (2049:Z) = 0 by decide]

theorem check_at {t : ℕ} (hl : 2 ≤ t) (ht : t ≤ 45) (x : Z) :
    (8 ≤ t → (rows h).back t x.val = true) ∧ (t ≤ 41 → (rows h).forward t x.val = true) ∧
    (11 ≤ t → t ≤ 41 → (rows h).fits t x.val = true) := by
  have hh := allBelow_spec (checks h t hl ht) x.val (ZMod.val_lt x)
  simp only [Rows.check,Bool.and_eq_true] at hh
  exact ⟨fun hh' => by simpa [hh'] using hh.1.1,fun hh' => by simpa [hh'] using hh.1.2,
    fun h1 h2 => by simpa [h1,h2] using hh.2⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
