import Uniform2754HighSourcePermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

variable (k : Fin 3) (t d : ℕ) (r : Site)
def pin (P : Ticket → Prop) (x : Ticket) := P x ∧ (Event.path k x).site (t+d)=r
def unitRate (j : ℕ) (P : Ticket → Prop) : ℕ :=
  if ∃ x, pin k t d r P x then 2^(11-(d-j)) else 0

theorem mass {j : ℕ} (ht : t+d≤44) (P : Ticket → Prop)
    (a : stableUntil k (t+j) (t+d) P) :
    probability (pin k t d r P) ≤ probability P * (unitRate k t d r j P / (2048:ℚ)) := by
  rw [unitRate]
  split
  next e =>
    have h := releasedPoint k ht r P a
    rw [show t+d-(t+j)=d-j by omega] at h
    unfold pin
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact h
  next e =>
    push Not at e
    have h : (fun x => Masks.ind (pin k t d r P x))=(fun _ : Ticket => (0:ℚ)) := by
      funext x
      simp only [Masks.ind,if_neg (e x)]
    rw [probability,h,avgConst,Nat.cast_zero,zero_div,mul_zero]

theorem rateMax (j : ℕ) (P : Ticket → Prop) : unitRate k t d r j P ≤ 2^(11-(d-j)) := by
  unfold unitRate
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem rateSupport (f : FrameOf) {j : ℕ} {z : ℤ} (P : Ticket → Prop)
    (hj : j≤d) (mark : ∀ x, P x → f.atSite j ((Event.path k x).site (t+j)) z) :
    possible (orient f.reverse f.site.val r.val d) z (d-j) (unitRate k t d r j P) := by
  refine ⟨rateMax _ _ _ _ _ _,?_⟩
  intro h
  unfold unitRate at h
  split at h
  next e =>
    obtain ⟨x,m,e⟩ := e
    have u := FrameOf.reachFrom (mark x m)
      (orientReach f.reverse f.site.val j (tapeReach (Event.path k x).site
        (Event.path k x).dir (Event.path k x).follows (t+j) (d-j)))
    rw [show t+j+(d-j)=t+d by omega,show j+(d-j)=d by omega,e] at u
    obtain ⟨v,hv,lv,mv⟩ := u
    exact ⟨v,hv,lv,by rw [mul_comm];exact mv.symm⟩
  contradiction
#print axioms mass
#print axioms rateSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
