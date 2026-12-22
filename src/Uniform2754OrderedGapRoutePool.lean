import Uniform2754OrderedGapRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type}

def checkRow (q : Paired.Window) (t : ℕ → ℕ) (S : Finset α)
    (U : α → Paired.Window) (X r : α → ℕ) :=
  let N := 4*(q.x+1)
  _root_.Uniform2754.Small.Packed.Columns.covers N
    (Radix.encode _root_.Uniform2754.Small.Packed.Columns.base N (fun d => t d * 2^129))
    (∑ j ∈ S, strip (X j) (Book.offset (U j).k (r j)) N)

theorem route_le (q : Paired.Window) (t : ℕ → ℕ) (S : Finset α)
    (U : α → Paired.Window) (X r : α → ℕ)
    (dest : ∀ j ∈ S, route n (U j) (r j) = q)
    (pop : ∀ j ∈ S, (U j).k+r j ≤ n)
    (count : S.card ≤ 2^18)
    (fit : ∀ j ∈ S, ∀ d < 4*(q.x+1), _root_.Uniform2754.Small.Packed.limb
      _root_.Uniform2754.Small.Packed.Columns.base (X j) (Book.offset (U j).k (r j)+d) < 2^232)
    (small : ∀ d < 4*(q.x+1), t d ≤ 2^104)
    (check : checkRow q t S U X r)
    (F : Prices) (nn : ∀ i w, 0 ≤ F i w) :
    (∑ j ∈ S, entry n (U j) (X j) (r j) F) ≤ arrival q t F := by
  have pay := pool_state S (4*(q.x+1)) X (fun j => Book.offset (U j).k (r j)) t
    count fit small check
  refine le_trans (le_of_eq (sum_congr rfl (fun j hj =>
    entry_eq q (X j) (r j) F (dest j hj) (pop j hj)))) ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (pay _ (slot_lt z (Nat.le_of_lt_succ (mem_range.mp hd))))
    (nn _ _)

#print axioms route_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
