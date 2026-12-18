import Uniform2754HighSourceOrbitLateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
abbrev OrderTag (n m : ℕ) := Finset (Fin n) × Fin m.factorial
abbrev Voucher (n m : ℕ) := OrderTag n m ⊕ OrderTag n m ⊕ (Fin m × OrderTag n (m-1))
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
def credit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) (u : OrderTag n m) :=
  if u.1∈((survivors (survivor k y) b)ᶜ).powersetCard m then
    Masks.ind ((survivors (survivor k y) b).card=c)* (F u *
      ∏ j ∈ u.1,Masks.ind ((v.plan u.1 u.2 j).hit k (b j)))
  else 0

theorem creditSum (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) :
    (∑ u,credit k y c v b F u) =
    Masks.ind ((survivors (survivor k y) b).card=c)*
      ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
        ∑ l : Fin m.factorial,F (T,l)* ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  let D := ((survivors (survivor k y) b)ᶜ).powersetCard m
  rw [←sum_subset (subset_univ D) (f:=fun T => ∑ l,credit k y c v b F (T,l))
    (by intro T _ h;unfold D at h;simp [credit,h])]
  apply sum_congr rfl
  intro T h
  unfold D at h
  simp only [credit,h,if_true,mul_sum]

theorem flatCredit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (w : ℚ) :
    (∑ u,credit k y c v b (fun _ => w) u)=routeCost k y c m v.plan b*w := by
  rw [creditSum,routeCost]
  simp only [←mul_sum]
  ring

variable (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket)
def stamp : Voucher n m → ℚ
  | .inl u => credit k y (c-1) v.same b
      (fun _ => Masks.ind (0<c)*Masks.ind (Twin.centered p (Event.path k y) z)) u
  | .inr (.inl u) => credit k y c v.absent b
      (fun _ => Masks.ind (¬Twin.centered p (Event.path k y) z)) u
  | .inr (.inr (j,u)) => credit k y c (v.used j) b
      (fun r => Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (v.seat j r.1 r.2).val.t=(v.seat j r.1 r.2).val.u)) u

theorem stampSum : (∑ u,stamp k y p c v b z u)=admission k y p c v b z := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [stamp]
  rw [flatCredit,flatCredit,Fintype.sum_prod_type]
  simp only [creditSum,admission,occupied]
  ring

theorem stampPos (u : Voucher n m) : 0 ≤ stamp k y p c v b z u := by
  rcases u with u|u|⟨j,u⟩ <;> simp only [stamp,credit] <;> split
  all_goals first | exact le_rfl | apply mul_nonneg (indPos _);apply mul_nonneg
  all_goals first | exact indPos _ | exact mul_nonneg (indPos _) (indPos _) |
    exact prod_nonneg fun _ _ => indPos _
#print axioms stampSum
#print axioms stampPos
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
