import Uniform2754IncompleteD1DirectFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {s : State} {c t : ℕ} {F : ℕ → State → ℚ}

theorem doubleFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (m : Marks) (next : ℕ) (a b : Bool) :
    Factors r.width c s.count
      (fun q => doublePart price (atLoad r q) t (F q) s m next a b) := by
  by_cases age : oldEnough r t b 8 = true
  · let p := fun x dist => (point r.width (t+1) dist (x && decide (t < r.start)) : ℚ) / unit
    have nn : 0 ≤ pairFactor s a b * p a 1024 * p b 1023 := by
      unfold pairFactor p
      positivity
    have core : Factors r.width c (s.count + (a.toNat+b.toNat))
        (fun q => actionValue price (atLoad r q) t (F q) s m (doubleMove s next a b)) :=
      actionFactor h price t s m (doubleMove s next a b)
    apply (core.advance.scale nn).congr
    intro q _
    have le : a = true → s.slots (atLoad r q) a ≤ q := by
      rintro rfl
      exact Nat.sub_le q _
    have le' : b = true → secondSlots (atLoad r q) s a b ≤ q := by
      rintro rfl
      exact (Nat.sub_le _ _).trans (Nat.sub_le q _)
    have eq := pairRatio r s q a b
    rw [doublePart]
    split
    · rw [totalFlat flat q _ _ _ a le,totalFlat flat q _ _ _ b le',Nat.cast_mul,Nat.cast_mul]
      unfold p
      rw [show ∀ x y z w u : ℚ, x*y*z*(w*u) = x*w*y*z*u from by intros; ring,←eq]
      ring
    · rename_i no
      have zero : secondSlots (atLoad r q) s a b = 0 := by
        have ht : oldEnough (atLoad r q) t b 8 = true := age
        simp [ht] at no
        exact no
      rw [zero,Nat.cast_zero,mul_zero] at eq
      rw [show ∀ x y z w u : ℚ, x*y*z*(w*u) = x*w*y*z*u from by intros; ring,←eq]
      simp
  apply Factors.zero.congr
  intro q _
  have ht : ¬oldEnough (atLoad r q) t b 8 = true := age
  simp [doublePart,ht]

#print axioms doubleFactor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
