import LateDirectGridRun
import LateDirectDuo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 2500000

def view (w : Run.State) : Window := ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

def pack (w : Window) : Run.State := ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

def page (X : Run.Values) : Page where
  fine i a w := X.fine i a (pack w)
  pool := X.pool

def product (sym : Bool) (E T : ℕ) (L : List Packed.Pair) :=
  (L.map (Run.item sym E T)).prod

theorem replicate (sym : Bool) (E T m : ℕ) (v : Packed.Pair) :
    product sym E T (List.replicate m v) = Run.item sym E T v ^ m := by
  simp [product,List.map_replicate,List.prod_replicate]

theorem append (sym : Bool) (E T : ℕ) (L K : List Packed.Pair) :
    product sym E T (L ++ K) = product sym E T L * product sym E T K := by
  simp only [product,List.map_append,List.prod_append]

theorem cohort (sym : Bool) (E T D a t m : ℕ) :
    product sym E T (Packed.cohort D a t m) = Run.chunk sym E T D a t m := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [Packed.cohort,Run.chunk]
    change Run.item sym E T _ * product sym E T (List.replicate m _) = _
    rw [replicate]
    rfl

theorem grid (sym : Bool) (E T u b n a : ℕ) (w : Run.State) :
    Run.grid sym E T u b n a w = product sym E T (rates u b n a (view w)) := by
  simp only [Run.grid,rates,Packed.detail,view]
  split_ifs <;> simp only [append,cohort,replicate] <;> rfl

theorem direct (E T u b n a : ℕ) (w : Run.State) :
    Run.grid false E T u b n a w = Packed.value (rates u b n a (view w)) E T := by
  rw [grid]
  rfl

theorem symmetric (E T u b n a : ℕ) (w : Run.State) :
    Run.grid true E T u b n a w = Packed.value (Diagonal.lift (rates u b n a (view w))) E T := by
  rw [grid]
  simp only [Packed.value,Diagonal.lift,List.map_map]
  rfl

theorem cap_le (L : List Packed.Pair) :
    Packed.value (Diagonal.lift L) 1 0 ≤ Packed.value L 1 1 := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih =>
    simp only [Packed.value,Diagonal.lift,List.map_cons,List.prod_cons,mul_one,mul_zero,add_zero] at *
    exact Nat.mul_le_mul (by omega) ih

theorem input {u b n a bits : ℕ} {w : Run.State}
    (size : w.k+w.x+w.y+w.z ≤ n) (cap : Run.grid false 1 1 u b n a w < 2^bits) :
    Input (rates u b n a (view w)) n w.k bits (Run.flat u b n a w bits)
      (Run.diagonal u b n a w bits) := by
  rw [direct] at cap
  refine ⟨?_,cap,?_,lt_of_le_of_lt (cap_le _) cap,symmetric _ _ _ _ _ _ _⟩
  · have count (j t m : ℕ) : (Packed.cohort (den u b) j t m).length = m := by
      cases m <;> simp [Packed.cohort]
    unfold rates
    split_ifs <;> simp only [Packed.detail,view,List.length_append,List.length_replicate,count] <;> omega
  rw [Run.flat,pow_mul,pow_mul,direct]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
