import HeavyColumnClip2752
import HeavyDateCompact2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff
open GuardPower.Exchange
attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool)
  (f : Timeline)

def unpack (q : ℕ) : Trials (Fin q) ≃ Bucket q × Ticket where
  toFun v := (fun i => v (.inr i),v (.inl ()))
  invFun y := Sum.elim (fun _ => y.2) y.1
  left_inv v := by funext i; cases i <;> rfl
  right_inv _ := rfl

def trial (v : Trials (Fin q)) :=
  let a := (unpack q v).1
  let r := (unpack q v).2
  if s.gate j a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = f
    then s.charge e j b a r else 0

theorem active_trial {v : Trials (Fin q)} (pos : 0 < trial s k j e b f v) :
    s.gate j (unpack q v).1 (unpack q v).2 ∧
      allowed (physical k q) (unpack q v).1 (unpack q v).2 ∧
      physicalPath k (unpack q v).1 (unpack q v).2 j = f := by
  by_contra no
  exact lt_irrefl 0 (by simpa only [trial,if_neg no] using pos : (0:ℚ) < 0)

theorem route_eq (gate : ∀ a r, s.gate j a r → Event.regular k a r) :
    routeMass k j (s.gate j) (s.charge e j b) f =
      guarded k (trial s k j e b f) := by
  have eq (v : Trials (Fin q)) :
      (if Guard (helper k v) (target k v) then trial s k j e b f v else 0) =
        trial s k j e b f v := by
    split
    · rfl
    rename_i bad
    have h : ¬ s.gate j (unpack q v).1 (unpack q v).2 := fun ok => bad (gate _ _ ok).2
    simp only [trial,h,false_and,if_false]
  rw [guarded]
  simp_rw [eq]
  rw [avgCongr (unpack q),avgProd]
  simp only [trial,Equiv.apply_symm_apply,routeMass]

#print axioms active_trial
#print axioms route_eq
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
