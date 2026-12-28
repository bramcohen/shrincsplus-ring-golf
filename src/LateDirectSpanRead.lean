import LateDirectSpanSeed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
open Finset _root_.Uniform2754.LateProduct.Fast.Bank.Run
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

def convertTick (t : Tick) : Span.Step := ⟨t.idle,t.fresh,t.joins,t.select⟩

def walk (n : ℕ) (L : List Tick) (F : Span.Row) :=
  L.foldr (fun t => Span.more n (convertTick t)) F

theorem join (n : ℕ) (L K : List Tick) (F : Span.Row) :
    walk n (L++K) F = walk n L (walk n K F) := by simp [walk]

theorem repeat_tick (n : ℕ) (t : Tick) (F : Span.Row) (m : ℕ) :
    walk n (List.replicate m t) F = Span.power n (convertTick t) F m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    change Span.more n (convertTick t) (walk n (List.replicate m t) F) = _
    rw [ih]
    simp only [Span.power,arg_eq]

theorem times_mul (x y : ℕ) : times x y = x*y := by
  cases x <;> simp [times]

theorem more_eq (n : ℕ) (t : Tick) (F : Span.Row) :
    Span.more n (convertTick t) F = push (2^Span.bits n) (n+1) t F := by
  funext a
  have add (x y : ℕ) : Nat.add x y = x+y := rfl
  have mul (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [Span.more,convertTick,times_mul,arg_eq,Nat.shiftRight_eq_div_pow,pow_mul,push,add,mul]
  rw [← add_assoc]

theorem walk_eq (n : ℕ) (keep : ℕ → Bool) (T : Levels) (L : List Tick) :
    walk n L (Span.seed n keep T) =
      packed (2^Span.bits n) (n+1) (count n) (source n keep T) L := by
  have h := funext (seed_eq n keep T)
  have step : (fun t => Span.more n (convertTick t)) = push (2^Span.bits n) (n+1) :=
    funext fun t => funext (more_eq n t)
  rw [walk,packed,h,step]

theorem room (n m : ℕ) (h : m ≤ n) :
    (2^224-1:ℕ)*(2^13)^m < 2^Span.bits n := by
  rw [Span.bits,pow_add,pow_mul]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by decide : 2^224-1 < 2^224) (by positivity))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem finish (n : ℕ) (keep : ℕ → Bool) (M : Finset ℕ) (T : Levels)
    (L : List Tick) (hk : ∀ d, keep d = true ↔ d ∈ M)
    (small : ∀ d a r, T d a r ≤ 2^224-1)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ 2^13) (len : L.length ≤ n) :
    walk n L (Span.seed n keep T) 0 &&& (2^Span.bits n-1) =
      ∑ j ∈ M, tickRun (T j) L j 0 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod,walk_eq]
  refine read ?_ ?_ (source_stop n keep T) size len (by decide) (room n L.length len)
  · intro a r d h
    rw [source_eq _ _ _ _ _ _ (by omega)]
    simp only [hk,if_pos h]
  intro a x
  dsimp only [source]
  split_ifs <;> first | exact small _ _ _ | exact Nat.zero_le _

theorem tick_mono {F G : ℕ → ℕ → ℕ} (L : List Tick) (d a r : ℕ)
    (h : ∀ i j, i+j+d ≤ a+r+L.length → F i j ≤ G i j) :
    tickRun F L d a r ≤ tickRun G L d a r := by
  induction L generalizing d a r with
  | nil =>
    by_cases hd : d = 0
    · subst d; exact h a r (by simp)
    simp [tickRun,hd]
  | cons t L ih =>
    rw [List.length_cons] at h
    change tickStep t (tickRun F L) d a r ≤ tickStep t (tickRun G L) d a r
    unfold tickStep
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih d a r ?_)) (Nat.mul_le_mul_left _ (ih d a (r+1) ?_)))
      (Nat.mul_le_mul_left _ (ih d (a+1) r ?_))) ?_
    · intro i j hij; exact h i j (by omega)
    · intro i j hij; exact h i j (by omega)
    · intro i j hij; exact h i j (by omega)
    split
    · exact le_rfl
    exact Nat.mul_le_mul_left _ (ih _ _ _ (fun i j hij => h i j (by omega)))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
