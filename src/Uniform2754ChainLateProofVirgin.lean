import Uniform2754ChainLateProofOffOwner

/-! Initial paths from different owners cannot meet before the first wrap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable (k : Fin 3) {t : ℕ}

theorem firstSite (x : Ticket) :
    (Event.path k x).site 0 = ringSite (Event.owner k x).val := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt ((Event.owner k x).isLt.trans_le
    ((Event.limits k).2.trans (by decide : 64 ≤ 2049)))).symm

theorem belowSpan (x : Ticket) (d : ℕ) :
    ((Event.path k x).site d).val < Event.width k * 2^d := by
  induction d with
  | zero =>
    rw [pow_zero,mul_one]
    exact (Event.owner k x).isLt
  | succ d ih =>
    rw [Path.follows,pow_succ,←mul_assoc]
    simp only [Alias29.step]
    refine lt_of_le_of_lt (Nat.mod_le _ 2049) ?_
    cases (Event.path k x).dir d <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem unwrapped {x y : Ticket} (small : Event.width k * 2^t ≤ 2049)
    (atSite : (Event.path k y).site t = (Event.path k x).site t) :
    (Event.path k y).site 0 = (Event.path k x).site 0 := by
  induction t with
  | zero => exact atSite
  | succ d ih =>
    rw [pow_succ,←mul_assoc] at small
    apply ih (by omega)
    have value (v : Ticket) : ((Event.path k v).site (d+1)).val =
        2*((Event.path k v).site d).val + ((Event.path k v).dir d).toNat := by
      rw [Path.follows]
      apply Nat.mod_eq_of_lt
      have := belowSpan k v d
      cases (Event.path k v).dir d <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have eq := congrArg Fin.val atSite
    rw [value,value] at eq
    apply Fin.ext
    cases h : (Event.path k y).dir d <;> cases g : (Event.path k x).dir d <;>
      simp only [h,g,Bool.toNat_true,Bool.toNat_false] at eq <;> omega

def separated (c s : Site) (dist : ℕ) :=
  dist ≤ 2049 ∧ (s = c ∨ c.val + dist ≤ s.val ∨ s.val + dist ≤ c.val)

def virginRate (width t dist : ℕ) :=
  if width * 2^t ≤ dist then (0:ℚ) else initialRate width t

theorem virginBound (ht : t ≤ 46) (x : Ticket) (s : Site) (dist : ℕ)
    (far : separated ((Event.path k x).site t) s dist) :
    probability (fun y => offOwner k (Event.owner k x) y ∧ (Event.path k y).site t = s) ≤
      probability (offOwner k (Event.owner k x)) * virginRate (Event.width k) t dist := by
  unfold virginRate
  split
  next small =>
    rw [mul_zero]
    have none (y : Ticket) :
        ¬(offOwner k (Event.owner k x) y ∧ (Event.path k y).site t = s) := by
      rintro ⟨h,rfl⟩
      obtain ⟨bound,e|e|e⟩ := far
      · exact h ((unwrapped k (small.trans bound) e).trans (firstSite k x))
      · have := belowSpan k y t
        omega
      · have := belowSpan k x t
        omega
    simp only [probability,Masks.ind,if_neg (none _),avgConst,le_refl]
  next => exact offRate k ht _ s

#print axioms virginBound
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
