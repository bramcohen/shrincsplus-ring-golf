import Alias29Trajectories
import Alias29Totals
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW Batch _root_.Alias29.Digest
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
variable {I K : Type} [Fintype I] [Fintype K]
structure HighLaw (c : Charges) where
  score : Fin 3 → (j : ℕ) → Bucket j → ℚ
  localBound : ∀ t j, umean (Bucket j) (score t j) ≤ c.f t j

theorem rollMono {J : Type} [Fintype J] [DecidableEq J] (ρ : Law J)
    {f g : (J → ℕ) → ℚ} (h : ∀ x, f x ≤ g x) (n : ℕ) (u : J → ℕ) :
    roll ρ f n u ≤ roll ρ g n u := by
  induction n generalizing u with
  | zero => exact h u
  | succ n ih =>
    rw [roll,roll]
    exact RootGame.mono ρ fun j => ih (tick u j)

theorem replaceRate (p q : ℚ) (f : ℕ → ℚ) (n : ℕ) (h : p=q ∨ f=(fun _ => 0)) :
    single p f n 0 = single q f n 0 := by
  rcases h with rfl|rfl
  · rfl
  · rw [Distinct.empty,Distinct.empty]
namespace HighLaw
variable {c : Charges} (a : HighLaw c)
variable (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (t : K → Carry)
    (μ : Law I) (y : Place → I → ℚ)
def readAt (k : K) (j : Place) (u : Place → ℕ) (H : Body u) :=
  if j ∈ (m k).allowed then a.score (tier j) (u j) (H j) else 0
def Replay := ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (conditionalDraw (m k) (t k)) (a.readAt m k j)
      (2^40+w.cap) (fun _ => 0) default

omit [Fintype K] in
theorem localPrice (k : K) (j : Place) (u : Place → ℕ) :
    umean (Body u) (a.readAt m k j u) ≤
      masked tier (fun z => (m z).allowed) c.f k j (u j) := by
  by_cases hj : j ∈ (m k).allowed
  · unfold readAt; simp only [masked,if_pos hj]
    exact (FitsCert.one (fun i => Bucket (u i)) j (a.score (tier j) (u j))).le.trans
      (a.localBound _ _)
  · unfold readAt; simp only [masked,if_neg hj]
    exact (umean_const _ _).le

omit [Fintype K] in
theorem atDraw (k : K) (j : Place) :
    batch (conditionalDraw (m k) (t k)) (a.readAt m k j)
      (2^40+w.cap) (fun _ => 0) default ≤
      single (Reweighted.rate (m k).weight (tier j))
        (masked tier (fun z => (m z).allowed) c.f k j) (2^40+w.cap) 0 := by
  rw [conditioned]
  refine (rollMono (m k).law (a.localPrice m k j) _ _).trans_eq ?_
  refine (Distinct.first (m k).law j
    (masked tier (fun z => (m z).allowed) c.f k j) (2^40+w.cap) (fun _ => 0)).trans ?_
  refine replaceRate _ _ _ _ ?_
  by_cases hj : j ∈ (m k).allowed
  · exact Or.inl ((m k).exactRate j hj)
  · exact Or.inr (if_neg hj)

theorem collectTotal {J : Type} [Fintype J] (v : J → I → ℚ) (g : J → K → ℚ)
    (h : ∀ j, μ.ev (v j) ≤ ν.ev (g j)) :
    μ.ev (sumAt v) ≤ ν.ev (fun k => ∑ j, g j k) := by
  unfold sumAt
  rw [interchange,interchange]
  exact sum_le_sum fun j _ => h j

theorem aggregate (h : a.Replay w ν m t μ y) :
    μ.ev (sumAt y) ≤ ν.ev (Distinct.total (2^40+w.cap)
      (fun k j => Reweighted.rate (m k).weight (tier j))
      (masked tier (fun k => (m k).allowed) c.f)) := by
  refine collectTotal ν μ y (fun j k => single (Reweighted.rate (m k).weight (tier j))
    (masked tier (fun z => (m z).allowed) c.f k j) (2^40+w.cap) 0) ?_
  exact fun j => (h j).trans (RootGame.mono ν fun k => a.atDraw w m t k j)

theorem bill (h : a.Replay w ν m t μ y) (other : I → ℚ)
    (excess : μ.ev other ≤ μ.ev (sumAt y)/2^127 + Cap.F w) :
    μ.ev other ≤ ν.ev (Distinct.total (2^40+w.cap)
      (fun k j => Reweighted.rate (m k).weight (tier j))
      (masked tier (fun k => (m k).allowed) c.f))/2^127 + Cap.F w :=
  excess.trans (add_le_add_left (div_le_div_of_nonneg_right
    (a.aggregate w ν m t μ y h) (by positivity)) _)
#print axioms bill
end HighLaw
end
end Short2755.Primary.RootGame.Alias29.Load
