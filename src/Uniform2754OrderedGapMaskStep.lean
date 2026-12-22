import Uniform2754OrderedGapGross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {P : Policy} {X Y : ℕ} {I J L M : Bill}

def lost (n m X : ℕ) (w : Paired.Window) (D : ℕ → ℚ) :=
  ∑ r ∈ range m, Directed.bill (gross w.k X r) * D (min n (w.k+r+w.x+w.y))

theorem bill_add (x y : ℕ) : Directed.bill (x+y) = Directed.bill x + Directed.bill y := by
  simp [Directed.bill,add_div]

theorem delivered_split {X Y Z : ℕ} (h : ∀ j < Book.offset w.k m,
    _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base Z j =
      _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base X j +
      _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base Y j)
    (F : Prices) :
    delivered n m Z w F = delivered n m X w F + delivered n m Y w F := by
  unfold delivered
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun r hr => sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ w.k+r
  · simp only [amount,if_pos hd,h _ (Book.port_range w.k m r d z.1 z.2 (mem_range.mp hr) hd).1,
      bill_add,add_mul]
  simp [amount,hd,Directed.bill]

theorem lost_le (size : Sized (Book.offset w.k m) X)
    (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1)
    {F : Prices} {D : ℕ → ℚ}
    (cap : ∀ i w, 0 ≤ F i w ∧ F i w ≤ D (min n (recentCount w))) :
    delivered n m X w F ≤ lost n m X w D := by
  unfold delivered lost
  refine sum_le_sum fun r hr => ?_
  rw [gross_sized size (mem_range.mp hr) lim pop]
  simp only [Directed.bill,Nat.cast_sum,sum_div,sum_mul]
  refine sum_le_sum fun z _ => sum_le_sum fun d _ => ?_
  by_cases hd : d ≤ w.k+r
  · have e : min n (recentCount (Single.scatter w n (w.k+r) d z.2)) =
        min n (w.k+r+w.x+w.y) := by
      simp only [Single.scatter,recentCount]
      omega
    exact mul_le_mul_of_nonneg_left ((cap _ _).2.trans (le_of_eq (congrArg D e))) (by positivity)
  simp [amount,hd]

theorem Pending.masked (x : Pending n u a m P w X I L) (y : Pending n u a m P w Y J M)
    (mask : ℕ) (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1) :
    Step n u a P (fun F D => I F D + J F D)
      (fun F D => delivered n m ((X+Y) &&& mask) w F +
        lost n m (X+Y-((X+Y) &&& mask)) w D + (L F D + M F D)) := by
  intro F D dn dm cap
  refine (x.advance.add y.advance F D dn dm cap).trans ?_
  dsimp only
  rw [add_add_add_comm,←delivered_split (Z:=X+Y) (fun _ hj => x.room.join y.room hj),
    delivered_split (Z:=X+Y) (fun j _ => mask_split (X+Y) mask j)]
  exact add_le_add (add_le_add le_rfl (lost_le ((x.room.sized y.room).rest mask) lim pop cap)) le_rfl

#print axioms Pending.masked

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
