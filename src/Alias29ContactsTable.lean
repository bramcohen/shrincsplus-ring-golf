import Alias29ContactsMark
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
structure Count where
 k : ℕ
 x : ℕ
 y : ℕ
 z : ℕ
 tx : ℕ
 ty : ℕ
 tz : ℕ
deriving DecidableEq,Repr
def Count.next (s : Count) (q n i hit : ℕ) : Count :=
 let rem := min s.y (q-n-s.x)
 ⟨i,n-i,s.x,rem,hit,s.tx,min s.ty rem⟩
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ} {g : H → Stage} {r : H → Run}
def Overlay.count (o : Overlay b g) : Count :=
 ⟨(centers g).card,(group b 1 g).card,(group b 2 g).card,o.z.card,
   (marks b 1 g).card,(marks b 2 g).card,o.tag.card⟩
def survivors (r : H → Run) := ∑ j, ((r j).atom 2).stay
def hit (detail : Bool) (r : H → Run) : ℕ :=
 if detail=true ∧ hasWide r then 1 else 0
theorem countLive (o : Overlay b g) (detail : Bool)
  (l : Legal b g r (useTag detail r)) (v : ∀ j, (r j).valid) :
  (centers (stepGroup b g r (useTag detail r))).card = survivors r := by
 rw [centers,survivors,card_eq_sum_ones,sum_filter]
 apply sum_congr rfl
 intro j _
 have a := l.nextAge o j
 have h := (Stage.atZero a.1).symm.trans a.2.1
 rw [Run.endStay _ _ (v j),if_congr h rfl rfl]
 cases ((r j).atSlot 3).live <;> rfl
theorem nextCount (o : Overlay b g) (detail : Bool)
  (l : Legal b g r (useTag detail r)) (v : ∀ j, (r j).valid) :
  ∃ next : Overlay (b+1) (stepGroup b g r (useTag detail r)),
    next.count = o.count.next (Fintype.card H) (moving r).card (survivors r) (hit detail r) := by
 obtain ⟨next,x,y,z,tx,ty,tz⟩ := l.transition o
 refine ⟨next,?_⟩
 rw [Overlay.count,x,y,tx,ty,tz,z,markCount,countLive o detail l v]
 rfl
def exactRate (u b : ℕ) (g : Stage) (r : Run) : ℚ :=
 if r=.dark then 1 else g.rate u b r.first
def overlayRate (u : ℕ) (o : Overlay b g) (j : H) (r : Run) : ℚ :=
 if r=.dark then 1 else Stage.price u b (o.bin j) (o.tagAt j) (decide (2 ≤ r.first))
def adjusted (detail : Bool) (r : H → Run) : ℚ :=
 if detail then if hasWide r then ((copies r 2:ℚ)-copies r 0)/2 else (copies r 0:ℚ)
 else (copies r 2:ℚ)
def coefficient (u : ℕ) (o : Overlay b g) (detail : Bool) (r : H → Run) : ℚ :=
 (∏ j, overlayRate u o j (r j)) * adjusted detail r / 16^(Fintype.card H)
omit [DecidableEq H] in
theorem exactPositive (u b : ℕ) (g : Stage) (r : Run) : 0 ≤ exactRate u b g r := by
 unfold exactRate
 split
 · exact zero_le_one
 exact Stage.ratePos ..
theorem coefficientBound (hu : Width u) (o : Overlay b g) (detail : Bool) (r : H → Run) :
  (∏ j, cost (g j) u b (useTag detail r j) (r j)) ≤ coefficient u o detail r := by
 have e (j : H) : cost (g j) u b (useTag detail r j) (r j) =
   exactRate u b (g j) (r j) * (((r j).atom (boost (useTag detail r j))).copies:ℚ)/16 := by
  by_cases a : r j=.dark
  · norm_num [cost,exactRate,a,Run.atom]
  simp [cost,exactRate,a]
 simp_rw [e]
 rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,coefficient,adjusted,← splitWeight]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 apply prod_le_prod (fun _ _ => exactPositive ..)
 intro j _
 unfold exactRate overlayRate
 split
 · exact le_rfl
 exact o.channel hu _ _
variable {X : Type} [DecidableEq X] {p : X → Path} {key : X → Fin u} {w : Path}
 {S : H → Finset X} {M : H → ℚ}
def dest (s : Count) (detail : Bool) (r : H → Run) : Count :=
 s.next (Fintype.card H) (moving r).card (survivors r) (hit detail r)
end
end Short2755.Primary.RootGame.Alias29.Reentry
