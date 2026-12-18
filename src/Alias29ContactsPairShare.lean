import Alias29ContactsPairPanel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {w : Window}

theorem resolveDiv (m : Mask) (Y : Bool → ℕ → ℚ) (c : ℚ) :
    resolve m Y / c = resolve m (fun v a => Y v a / c) := by
  unfold resolve;split <;> ring

theorem resolveAvg (m : Mask) (Y : Bits 4 → Bool → ℕ → ℚ) :
    avg (fun x => resolve m (Y x)) = resolve m (fun v a => avg (fun x => Y x v a)) := by
  unfold avg resolve
  split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib] <;> ring

def shared (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Scalar) :=
  ∑ d : Mask, let m := needMask i d
    resolve m (fun v a => ticketPrice u b w.k n m v d (fun s =>
      F (pending d) (paid j d) (advanceWindow w q (populationSize w.k n) s a)))

theorem sharedEq (h : weight g u b p ≠ 0) (r : Fits b g w)
    (l : populationSize w.k (load p) ≤ Fintype.card H) (i j : Bool) (F : Scalar) :
    avg (fun x => oriented g u b x F w i j p) =
      shared u b (Fintype.card H) w i j (load p) F := by
  unfold oriented shared
  rw [avgSeries]
  apply sum_congr rfl
  intro d _
  let m := needMask i d
  let V (a s : ℕ) := F (pending d) (paid j d)
    (advanceWindow w (Fintype.card H) (populationSize w.k (load p)) s a)
  let Y (x : Bits 4) (v : Bool) (a : ℕ) := normalizedPrice m (stencil b x) v d (V a) g u b p
  refine Eq.trans (b:=avg fun x => resolve m (Y x)) ?_ ?_
  · apply congrArg avg
    funext x
    exact (congrArg (· / (radix b:ℚ)^Fintype.card H) (peel g u b (stencil b x) m p
      (fun a y z => avg (fun t => Masks.ind (matchesMask b d y z t)) * V a (stays y)))).trans
      (resolveDiv _ _ _)
  rw [resolveAvg]
  apply congrArg (resolve m)
  funext v a
  simp_rw [Y,shortPrice _ _ _ _ _ h r l]
  exact ticketEq u b w.k (load p) m v d (V a)
#print axioms sharedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
