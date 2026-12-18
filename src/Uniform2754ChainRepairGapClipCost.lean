import Uniform2754ChainRepairGapLoadCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def clipped (n h cut : ℕ) (A : ℕ → ℕ → ℚ) (d : ℚ) (x y : ℕ) :=
  if h+x+y > n then 0 else if h+x+y ≤ cut then max 0 (A x y) else 16^(x+y)*d

def Pays (u b n h cut : ℕ) (s : Summary) (A : ℕ → ℕ → ℚ) (q : ℚ) :=
  ∃ d : ℚ,0 ≤ d ∧
    (∀ x y,h+x+y ≤ n → cut < h+x+y → A x y ≤ 16^(x+y)*d) ∧
    packed u b n s (clipped n h cut A d) ≤ q

theorem capLoads (r : Describes b g w) {p : Pick (Fin n)} (h : weight g u b p ≠ 0) :
    w.k + w.x + load p false + load p true ≤ n := by
  have z : (atAge b g 0).card + (atAge b g 1).card + load p false + load p true ≤
      (univ : Finset (Fin n)).card := by
    simp only [atAge,load,card_eq_sum_ones,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases l : ageAt b (g j)=0
    · simp [l,validOff h _ ((legalAge (r.reach.1.1 j)).1.mp l)]
    by_cases t : ageAt b (g j)=1
    · have y : p j=none := by
        cases e : p j
        · rfl
        apply False.elim;apply h
        apply prod_eq_zero (mem_univ j)
        rw [e]
        cases m : g j with
        | centered | pending => simp [m,ageAt] at t
        | released a i rad mark =>
          rw [m] at t
          change min 4 (b-a)=1 at t
          simp [Status.live,sideRate,Status.rate,enter,show b-a≤1 by omega]
      simp [y,t]
    cases e : p j with
    | none => simp [l,t]
    | some x => cases x <;> simp [l,t]
  rw [card_univ,Fintype.card_fin,r.k,r.x] at z
  exact z

theorem coverClip (hu : Width u) (hb : b < 11) (h : Describes b g w)
    {A : ℕ → ℕ → ℚ} {q : ℚ} {cut : ℕ} (X : Pick (Fin n) → ℚ)
    (e : ∀ p,X p = A (load p false) (load p true))
    (z : Pays u b n (w.k+w.x) cut (summary b g) A q) :
    (∑ p,weight g u b p * X p) ≤ q := by
  obtain ⟨d,hd,t,r⟩ := z
  refine le_trans ?_ ((tabulate hu hb h.reach _ ?_).trans r)
  · refine sum_le_sum fun p _ => ?_
    by_cases h0 : weight g u b p=0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => rateNonneg ..)
    have m := capLoads h h0
    rw [e,clipped,if_neg (not_lt.mpr m)]
    split
    · exact le_max_right ..
    exact t _ _ m (by omega)
  intro x y
  unfold clipped
  split_ifs
  · exact le_rfl
  · exact le_max_left ..
  exact mul_nonneg (by positivity) hd
#print axioms coverClip
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
