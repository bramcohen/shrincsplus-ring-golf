import Uniform2754ChainRimLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000





variable {T : Type} [DecidableEq T]

theorem mixGood {A : Vectors} (pos : Safe A) {f : ℕ → ℚ} (nn : ∀ i,0 ≤ f i) (i : ℕ) :
    0 ≤ mix A f i := by
  induction A generalizing i with
  | nil => exact nn _
  | cons p A ih =>
    have h := pos p (by simp)
    have tail : Safe A := fun t ht => pos t (List.mem_cons_of_mem _ ht)
    rw [mix]
    exact add_nonneg (mul_nonneg h.1 (ih tail _)) (mul_nonneg h.2 (ih tail _))

def restPrices (n H s k : ℕ) := sleepers n (H-k-s)

theorem cellLift (A Y : Vectors) (pa : Safe A) (py : Safe Y) (e s R r n c : ℕ)
    (U : Finset T) (w w' : T → ℚ) (z z' : T → ℕ) (H H' : ℕ)
    (cs cs' : List Assignment.Block)
    (part : Assignment.Partition w z U cs) (part' : Assignment.Partition w' z' U cs')
    (nn : ∀ i ∈ U,0 ≤ w i) (le : ∀ i ∈ U,w i ≤ w' i)
    (higher : ∀ x ∈ U.powerset,H - (∑ i ∈ x,z i) ≤ H' - (∑ i ∈ x,z' i)) :
    cell A.length e s R r cs A Y (restPrices n H s) c ≤
      cell A.length e s R r cs' A Y (restPrices n H' s) c := by
  unfold cell
  rw [←adjEntry _ _ _ _ _ _ _ _ _,←adjEntry _ _ _ _ _ _ _ _ _]
  apply mixMono _ pa
  intro i
  unfold bill
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←tally part,←tally part']
  apply sum_le_sum
  intro x hx
  have sub := mem_powerset.mp hx
  by_cases eq : x.card = A.length + (e-s-r)
  · simp only [if_pos eq,mixCat,restPrices]
    have p : ∀ t ∈ x,0 ≤ w t := fun t ht => nn t (sub ht)
    exact mul_le_mul (prod_le_prod p (fun t ht => le t (sub ht)))
      (mixMono _ py _ _ (sleepLe _ _ (Nat.sub_le_sub_right (higher x hx) _)) _)
      (mixGood py (fun _ => sleepingNN ..) _)
      (prod_nonneg fun t ht => (p t ht).trans (le t (sub ht)))
  simp [eq]

theorem remainderLift {J : Type} [Fintype J] [DecidableEq J]
    (k : T ↪ J) (z z' : J → ℕ) (le : ∀ i,z i ≤ z' i)
    (x : Finset T) :
    (∑ j,z j) - (∑ i ∈ x,z (k i)) ≤ (∑ j,z' j) - (∑ i ∈ x,z' (k i)) := by
  have t := sum_add_sum_compl (x.image k) z
  have t' := sum_add_sum_compl (x.image k) z'
  have bd := sum_le_sum (s:=(x.image k)ᶜ) (fun i _ => le i)
  rw [sum_image k.injective.injOn] at t t'
  omega

#print axioms cellLift
#print axioms remainderLift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
