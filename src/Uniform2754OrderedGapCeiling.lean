import Uniform2754OrderedGapSeedEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



def rise (d v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => rise d v k + Book.rounded (rise d v k) d

theorem rise_succ (d v k : ℕ) :
    rise d v (k+1) = rise d v k + Book.rounded (rise d v k) d := by rw [rise]

theorem rise_mono (d v : ℕ) : Monotone (rise d v) :=
  monotone_nat_of_le_succ fun k => by rw [rise_succ];exact Nat.le_add_right ..

theorem rise_add (d v i j : ℕ) : rise d (rise d v i) j = rise d v (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rise_succ,ih,←Nat.add_assoc,rise_succ]

theorem grow_bound {D h d v : ℕ} (A : ℕ → ℕ) (hd : 0 < D)
    (dp : 0 < d) (cost : 32*h*d ≤ D) (cap : ∀ p, A p ≤ v) (k p : ℕ) :
    Replay.extend D h A k p ≤ rise d v k := by
  induction k generalizing p with
  | zero => exact cap p
  | succ k ih =>
    rw [Replay.extend,rise_succ]
    cases p with
    | zero => exact (ih 0).trans (Nat.le_add_right ..)
    | succ p =>
      rw [Replay.next,Nat.add_eq,Nat.mul_eq,Nat.mul_eq]
      refine Nat.add_le_add (ih _) ?_
      let t := rise d v k
      have e : Replay.extend D h A k p * (32*h) ≤ Book.rounded t d * D := by
        calc
          _ ≤ (Book.rounded t d * d) * (32*h) :=
            Nat.mul_le_mul_right _ ((ih p).trans (book_rounded_ge t d dp))
          _ = Book.rounded t d * (32*h*d) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ cost
      change (Replay.extend D h A k p * (32*h) + D - 1)/D ≤ Book.rounded t d
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul (Book.rounded t d) D]
      omega

theorem head_size (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (w : Paired.Window) (hz : w.z ≤ n) (p : ℕ) : headRate n u a w p ≤ 2^72 := by
  have hd := (validUnit hu ha).1
  have slow : 32 * num u a * 64 ≤ den u a := by
    rcases hu with rfl|rfl|rfl <;> unfold num den <;> split_ifs <;> decide
  have light : 32 * Arrival.unit u a * 64 ≤ den u a := by unfold Arrival.unit;omega
  have heavy : 32 * (4*Arrival.unit u a) * 16 ≤ den u a := by unfold Arrival.unit;omega
  let f := n-w.k-w.x-w.y-w.z
  let g := w.z-Arrival.bit w.tz
  let h := Arrival.bit w.ty+Arrival.bit w.tz
  have fg : f+g ≤ 73 := by unfold f g;omega
  have hh : h ≤ 2 := by unfold h Arrival.bit;split_ifs <;> omega
  have a0 (j) : Replay.first j ≤ 2^68 := by unfold Replay.first;split <;> simp
  have a1 := grow_bound Replay.first hd (by decide : 0 < 64) slow a0 f
  have a2 := grow_bound _ hd (by decide : 0 < 64) light a1 g
  rw [rise_add] at a2
  have a3 := grow_bound _ hd (by decide : 0 < 16) heavy
    (fun j => (a2 j).trans (rise_mono _ _ fg)) h p
  exact a3.trans ((rise_mono _ _ hh).trans (by decide +kernel))

#print axioms head_size

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
