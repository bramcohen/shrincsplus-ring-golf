import Uniform2754OutsideTripleFutureBudget
import Uniform2754OutsideTripleFutureRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Repair

/-- All non-direction coordinates, the owner, past and future direction
bits and the site at which the retained18 suffix begins. -/
def retained18 (k : Fin 3) (t : ℕ) (x : Ticket) :=
  ((draw k x).1.1,(draw k x).2,
   (fun i : Fin 44 => if i.val < t-10 ∨ t+18 ≤ i.val then (draw k x).1.2 i else false),
   (Event.path k x).site (t+18))

variable {k : Fin 3} {t s n : ℕ} {r x y : Ticket} {e : Token}

theorem keep18 (h : same k s x y) (lo : t-10 ≤ s) (hi : s+22 ≤ t+18) (endp : t+18 ≤ 44) :
    retained18 k t x = retained18 k t y := by
  have finish (u : ℕ) (hu : s+22 ≤ u) (u44 : u ≤ 44) :
      (Event.path k x).site u = (Event.path k y).site u := by
    induction u, hu using Nat.le_induction with
    | base => exact h.2
    | succ u hu ih =>
      have b : (Event.path k x).dir u = (Event.path k y).dir u :=
        h.1.2.2 ⟨u,by omega⟩ (Or.inr hu)
      rw [Path.follows,Path.follows,ih (by omega),b]
  refine Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext ?_ (finish _ hi endp)))
  funext i
  dsimp only [retained18]
  split
  · exact h.1.2.2 i (by omega)
  rfl

open Repair.Future

private theorem shallow {c x : ℕ} (h : c < 6) {w : Ticket}
    (p : Future.present k t r (c,x) w) : At k t r (c,x) w := by
  obtain ⟨⟨d,z⟩,_,eq,v⟩ := p
  have hi : d ≤ 6 := by simp [Future.group] at eq; omega
  rw [show Future.group (d,z) = (d,z) by simp [Future.group,min_eq_right hi,Nat.sub_eq_zero_of_le hi]] at eq
  rw [←eq]
  exact v

private theorem deep {x : ℕ} {w : Ticket}
    (p : Future.present k t r (6,x) w) :
    ∃ a : Fin 4, block k t r (6+a.val) a.val (x * Geometry.size a.val) w := by
  obtain ⟨⟨d,z⟩,mem,eq,v⟩ := p
  have top := ((mem_tokens _).mp mem).1
  change d < 10 at top
  simp [Future.group] at eq
  have lo : 6 ≤ d := by omega
  refine ⟨⟨d-6,by omega⟩,z,?_,?_,?_⟩
  · interval_cases d <;> norm_num [Geometry.size] at eq ⊢ <;> omega
  · interval_cases d <;> norm_num [Geometry.size] at eq ⊢ <;> omega
  · dsimp only
    rw [show 6+(d-6)=d by omega]
    exact v

set_option linter.constructorNameAsVariable false in
/-- Any nonnegative mass depending only on the owner, non-direction fields,
the prefix through t−10 and the suffix from t+18. -/
theorem repair18 (early : 10 ≤ t) (late : t ≤ 26) (r : Ticket)
    {W : Bucket n → ℚ} (pos : ∀ a,0 ≤ W a) (hn : n ≤ 28)
    (invar : ∀ a : Bucket n, ∀ j, ∀ x y, retained18 k t x = retained18 k t y →
      W (update a j x) = W (update a j y)) :
    mass W (fun a => repair t k n a r) ≤ 1/3700 * ∑ a,W a := by
  apply groupedRepair pos _ (by omega) hn
  rintro j ⟨c,x⟩ mem a
  have h := ((mem_short _).mp mem).1
  change c < 7 at h
  by_cases lo : c<6
  · have rate : Repair.Local k t r W j (c,x) (1/2047) := by
      refine stable (s:=t-10+c) (by dsimp;omega) (by omega) pos ?_
      intro b y z _ u
      exact (invar b j y z (keep18 u (by omega) (by omega) (by omega))).le
    rw [show (mult (c,x):ℚ)=1 by simp [mult,show c ≠ 6 by omega]]
    refine le_trans (sum_le_sum ?_) (rate a)
    intro w _
    split
    · rename_i g
      rw [if_pos (shallow lo g)]
    exact ite_nonneg (pos _) le_rfl
  have eq : c=6 := by omega
  subst c
  let B := fun i : Fin 4 => block k t r (6+i.val) i.val (x * Geometry.size i.val)
  let f := fun w => W (update a j w)
  refine (coverCost (Future.present k t r (6,x)) B f (fun _ => pos _) (fun _ p => deep p)).trans ?_
  have cost (i : Fin 4) : (∑ w, if B i w then f w else 0) ≤
      (2^i.val/2047:ℚ) * ∑ w,f w := by
    refine blockPrice (s:=t-10+6) (by omega) (by omega) (by omega) f (fun _ => pos _) ?_
    intro w z h
    exact (invar a j w z (keep18 h (by omega) (by omega) (by omega))).le
  refine (sum_le_sum (fun i _ => cost i)).trans ?_
  rw [←sum_mul]
  exact le_of_eq (congrArg (fun q : ℚ => q * ∑ w,f w)
    (show (∑ i : Fin 4,(2^i.val/2047:ℚ)) = mult (6,x)/ (2047:ℚ) by
      norm_num [Fin.sum_univ_succ,mult]))
#print axioms repair18
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
