import Uniform2754IncompleteD1Pascal
import Uniform2754IncompleteD1RouteRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem flatRangeSum {α : Type} (n : ℕ) (g : ℕ → List α) (f : α → ℚ) :
    (((List.range n).flatMap g).map f).sum =
      ∑ i ∈ range n, ((g i).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

theorem scaledMapSum {α : Type} (xs : List α) (f g : α → ℚ) (c : ℚ)
    (eq : ∀ x ∈ xs, f x = c * g x) :
    (xs.map f).sum = c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,
      eq x List.mem_cons_self,ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))]

theorem factorShift {k d : ℕ} (h : d ≤ k) (c m : ℕ) (z : ℚ) :
    ((↑(c * m * 2^(k-d) : ℕ) : ℚ) * z) =
      (2:ℚ)^k * c * (m / (2:ℚ)^d * z) := by
  push_cast
  conv_rhs => rw [←Nat.sub_add_cancel h,pow_add]
  have nz : (2:ℚ)^d ≠ 0 := pow_ne_zero _ (by decide)
  calc
    _ = (2:ℚ)^(k-d) * c * (2^d * (m / (2:ℚ)^d)) * z := by
      rw [mul_div_cancel₀ _ nz]
      ac_rfl
    _ = _ := by ac_rfl

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

structure Parcel where
  dest : State
  active : ℕ
  factor : ℕ
  word : ℕ

def rowValue (phase w : ℕ) (f : State → ℚ) (s : State) (a x : ℕ) :=
  let ms := maskDict phase a
  ∑ i ∈ range ms.length, (digit w i x : ℚ) * f (masked s (ms.getD i {}))

def Parcel.value (phase w : ℕ) (f : State → ℚ) (p : Parcel) :=
  (p.factor : ℚ) * rowValue phase w f p.dest p.active p.word

def openParcel (r : Row) (t : ℕ) (s : State) (a h j w x : ℕ) (v : Move) : Parcel :=
  let i := routeNumber a s.center h v.check
  let e := openCell (t%4) a i
  ⟨masked (target r t s {} v) {}, cellDest a i,
    (s.center-a).choose j * v.weight * 2^(128-v.shift), e.run w x⟩

def openParcels (r : Row) (t : ℕ) (s : State) (a w x : ℕ) :=
  (List.range (a+1)).flatMap fun h =>
    (List.range (s.center-a+1)).flatMap fun j =>
      (uniformMoves r t s (j+h)).map (openParcel r t s a h j w x)

theorem openParcelEq (r : Row) (t : ℕ) (s : State) (a h j w x : ℕ) (v : Move)
    (f : State → ℚ) (le : v.shift ≤ 128) :
    Parcel.value (t%4+1) w f (openParcel r t s a h j w x v) =
      (2:ℚ)^128 * (s.center-a).choose j *
        ((v.weight : ℚ) / 2^v.shift * openOut r t f s a h w x v) := by
  exact factorShift le _ _ (openOut r t f s a h w x v)

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
