import HeavyNearSource2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

variable (u : Term q)

def Named (m : ℕ) (i : Fin q) : Prop :=
  ∃ w : Fin u.1.length, Contacts.Sieve.Large.Direct.near (u.1.get w) ∧
    (u.1.get w).1.val = m ∧ u.2.2 (.inl w) = i

theorem name {m : ℕ} (e : Enumerated u.1) (tag : nearTag u.1 = m+1) :
    ∃! i, Named u m i := by
  have ex : ∃ x ∈ u.1.toFinset, Contacts.Sieve.Large.Direct.near x := by
    by_contra no
    have hz : nearTag u.1 = 0 := (Contacts.Sieve.Large.Profile.zero _ _).mpr no
    omega
  obtain ⟨x,hx,nx⟩ := ex
  obtain ⟨w,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
  have hw := near_age e (List.get_mem u.1 w) nx
  refine ⟨u.2.2 (.inl w),⟨w,nx,by omega,rfl⟩,?_⟩
  rintro _ ⟨v,nv,_,rfl⟩
  have nd : u.1.Nodup := e.increasing.imp (by
    intro a b h eq
    subst b
    exact (lt_irrefl _) h.1)
  have h := nd.get_inj_iff.mp (near_unique e (List.get_mem u.1 v) (List.get_mem u.1 w) nv nx)
  rw [h]

theorem locate (a : Bucket q) (hj : j < 36) {m : ℕ} (hm : m < 6)
    (zero : zeroPrefix k r j hj (m+1)) (i : Fin q) (hi : Named u m i)
    (pass : passes (firstFrame k r j) (Event.tapes k a) (j+1) u) :
    (Event.path k (a i)).site (j+1+m) =
      source ((Event.path k r).site (j+1+m)) (Event.turn r (j+1+m)) := by
  obtain ⟨w,nw,rfl,rfl⟩ := hi
  have h := (pass (.inl w)).2.2
  simp only [pickAge,coordX] at h
  unfold Contacts.Sieve.Large.Direct.near at nw
  rw [nw,Nat.cast_pow,Nat.cast_ofNat] at h
  have hp : zeroPrefix k r j hj (u.1.get w).1.val := by
    unfold zeroPrefix at zero ⊢
    rw [zeros,Bool.and_eq_true] at zero
    exact zero.1
  have hs := offset h (at_size k r j hj hm.le hp)
  rw [zero_bit k r j hj hm zero] at hs
  exact hs
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.name
#print axioms MarkerTerms.NearArc.locate
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
