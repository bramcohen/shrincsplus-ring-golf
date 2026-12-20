import Uniform2754LatePrefixNested
import Uniform2754LatePrefixMarked

/-! Undo the binomial grouping and the thinning denominator. This
identity holds for either target bit, before averaging pending lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ}

def remaining (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (a : ℕ) :=
  (2:ℚ)^s.center * afterThin price r t f s m a

theorem physical_step (price : Price) (r : Row) (f : State → ℚ) (source s : State)
    (eq : source.reset r t = s)
    (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (c : Bool) (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (mask : Fin n → ℕ) (marks : s.marks.active = l.map mask) (size : s.center = K.card) :
    ∑ S ∈ K.powerset, probability (history (prescribe H K t (thinBits c S))) *
        remaining price r t f s (partitionMarks mask (S ∩ l.toFinset) l) (S \ l.toFinset).card =
      probability (history H) * step price r t f source := by
  unfold remaining
  have h := marked_thinning H K hi ready c l hl sub mask (afterThin price r t f s)
  rw [step_nested price r t f s source eq, marks, List.length_map,size]
  simp_rw [show ∀ x y : ℚ, x * (2^K.card * y) = 2^K.card * (x*y)
    from fun x y => mul_left_comm _ _ _]
  rw [←mul_sum,h,←mul_assoc, mul_left_comm ((2:ℚ)^K.card), ←mul_pow,
    show (2:ℚ)*(1/2) = 1 by norm_num,one_pow,mul_one]

#print axioms physical_step
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
