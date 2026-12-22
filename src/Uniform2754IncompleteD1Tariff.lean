import Uniform2754IncompleteD1GroupIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.RankMask
variable {q : ℕ} {j : Fin 44}

def rawCharge (k : Fin 3) (a : RouteCase q j) (z : ℕ × ℕ) :=
  (if groupIndex k a = z then bestCharge k a else 0) *
    Fintype.card RawRoute * Fintype.card (Fin q → RawRoute)

def classBill (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ)
    (b : Trace q j.val) (x : Ticket) (y : Fin q → Ticket) :=
  rawCharge (j:=j) k (x.1,fun i => (y i).1,b) z

theorem rawNN (k : Fin 3) (a : RouteCase q j) (z : ℕ × ℕ) : 0 ≤ rawCharge k a z := by
  unfold rawCharge
  refine mul_nonneg (mul_nonneg ?_ (by positivity)) (by positivity)
  split
  · exact bestNN _ _
  · exact le_rfl

private theorem cancelMean {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    [Nonempty X] [Nonempty Y] (m : X × Y × T → ℚ) :
    avg (fun x => avg (fun y => ∑ t, m (x,y,t) * Fintype.card X * Fintype.card Y)) =
    ∑ a, m a := by
  have hx : (Fintype.card X : ℚ) ≠ 0 := by positivity
  have hy : (Fintype.card Y : ℚ) ≠ 0 := by positivity
  simp only [avg,Fintype.sum_prod_type,sum_div,mul_div_cancel_right₀ _ hy,
    mul_div_cancel_right₀ _ hx]

theorem massBill (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) :
    avg (fun x => avg (fun y => ∑ b, classBill k j q z b x y)) = groupMass k j q z := by
  refine Eq.trans (joint_split (I:=Fin q) (fun x y _ _ =>
    ∑ b, rawCharge (j:=j) k (x,y,b) z)) ?_
  let _ : Nonempty Paths.Vector11 := ⟨vectorOf (dummy (Classical.arbitrary RawRoute))⟩
  simp only [avgConst]
  rw [groupMass,sum_filter]
  exact cancelMean (fun a : RouteCase q j => if groupIndex k a = z then bestCharge k a else 0)

#print axioms massBill
#print axioms rawNN
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
