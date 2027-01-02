import Uniform2752LargeFirstHorizon
import Uniform2752LargeFirstWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Witness
open Contacts Contacts.Masks
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions loc)
variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ}

def tested (C : Finset L) (g : Fin n → L) (l : L) : Bool :=
  decide (l ∈ C ∨ ∃ j, g j = l)

theorem tested_region {a : L → End} {b : End} {g : Fin n → L}
    (cov : covers (fun l => supplies (a l) b) (home a b) g)
    (l : L) (hit : tested (home a b) g l = true) :
    (a l).x = b.x ∨ (a l).x ∈ regions b.x := by
  rcases of_decide_eq_true hit with h|⟨j,rfl⟩
  · exact Or.inl (mem_filter.mp h).2
  right
  apply loc (fun e => cov.2.1 j (mem_filter.mpr ⟨mem_univ _,e⟩))
  apply touchSupport
  apply affectsTouch
  obtain ⟨i,h⟩ := cov.2.2.1 j
  change supplies (a (g j)) b i at h
  unfold supplies at h
  split at h
  · exact Or.inr (Or.inl h)
  split at h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases h with r|x
  · exact Or.inl r
  exact Or.inr (Or.inr (Or.inr ⟨_,x⟩))

theorem transfer {a a' : L → End} {b : End} {C : Finset L} {g : Fin n → L}
    (cov : covers (fun l => supplies (a l) b) C g)
    (same : ∀ l, tested C g l = true → a' l = a l) :
    covers (fun l => supplies (a' l) b) C g := by
  have eq (j : Fin n) : a' (g j) = a (g j) :=
    same _ (decide_eq_true (Or.inr ⟨j,rfl⟩))
  refine ⟨cov.1,cov.2.1,fun j => ?_,fun i => ?_⟩
  · obtain ⟨i,h⟩ := cov.2.2.1 j
    exact ⟨i,by change supplies (a' (g j)) b i; rw [eq]; exact h⟩
  rcases cov.2.2.2 i with ⟨l,hl,h⟩|⟨j,h⟩
  · exact Or.inl ⟨l,hl,by change supplies (a' l) b i; rw [same l (decide_eq_true (Or.inl hl))]; exact h⟩
  exact Or.inr ⟨j,by change supplies (a' (g j)) b i; rw [eq]; exact h⟩

end Witness

namespace Refresh
open Contacts Contacts.Masks Witness Donor
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions)

theorem carry_witness {q n : ℕ} {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} (ok : realizes p A f)
    (dates : ∀ u ∈ A, datedSite w u)
    {a a' : Fin q → End} {b : End} {g : Fin n → Fin q}
    (site : ∀ l, (a l).x = p.pos l 44) (target : b.x = w.site 44)
    (cov : Witness.covers (fun l => supplies (a l) b) (home a b) g)
    (t : Fin q → Path)
    (same : ∀ l i, i ≤ Columns.horizon (tested (home a b) g l) → (t l).site i = p.pos l i)
    (ends : ∀ l, tested (home a b) g l = true → a' l = a l)
    (new : ∀ l, (a' l).x = (t l).site 44) :
    (∀ u : A, ((t (f u)).site u.val.1).val = u.val.2) ∧
      home a' b = home a b ∧ Witness.covers (fun l => supplies (a' l) b) (home a' b) g := by
  have sameHome : home a' b = home a b := by
    ext l
    have le : 44 ≤ Columns.horizon (tested (home a b) g l) := by
      unfold Columns.horizon
      split <;> decide
    simp only [home,mem_filter,mem_univ,true_and,new l,same l 44 le,site l]
  refine ⟨carry_labels ok dates (tested (home a b) g) ?_ t same,sameHome,?_⟩
  · intro l h
    rw [← site,← target]
    exact tested_region cov l h
  rw [sameHome]
  exact Witness.transfer cov ends

end Refresh

namespace Witness
open Contacts Contacts.Masks

variable {L : Type} [Fintype L] [DecidableEq L]

def outside (a : L → End) (b : End) (n : Fin 5) (g : Fin n.val → L) : ℚ :=
  if covers (fun l => supplies (a l) b) (home a b) g then 1 else 0

theorem outside_nonneg (a : L → End) (b : End) (n : Fin 5) (g : Fin n.val → L) :
    0 ≤ outside a b n g := by unfold outside; split <;> norm_num

theorem outside_total (a : L → End) (b : End) (x : ℚ) (hx : 0 ≤ x) :
    (if Guard a b then x else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → L, if covers (fun l => supplies (a l) b) (home a b) g
        then x else 0) / (n.val.factorial : ℚ) := by
  have h := guard_bound a b (outside a b) (outside_nonneg a b)
    (fun n g cov _ => by rw [outside,if_pos cov])
  have m := mul_le_mul_of_nonneg_right h hx
  simpa only [ind,quote,outside,sum_mul,div_mul_eq_mul_div,ite_mul,one_mul,zero_mul] using m

end Witness

#print axioms Witness.tested_region
#print axioms Witness.transfer
#print axioms Refresh.carry_witness
#print axioms Witness.outside_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
