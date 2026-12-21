import Uniform2754LatePrefixCutProb
import Uniform2754LatePrefixDirectCost

/-! For newly used lanes charge a point rate to the previous
account. A single also specifies one direction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem exact_pair_site (h : Legal k w.x w.y w.tr) {l : Bool → Fin n}
    (e : atTime w.tr t = some (.inr l)) (b : Bool) :
    (Event.path k (w.y (l b))).site (t+1) = pairSite (Event.path k w.x) t b := by
  unfold atTime at e
  split at e
  · rename_i lt
    obtain ⟨off,serve⟩ := (h.double ⟨t,lt⟩ l e).2 b
    exact other_only off serve
  · contradiction

def laneRate (k : Fin 3) (w : Sample n j) (t : ℕ) (a : ℕ) (g : GoalSite) (i : Fin n) :=
  unitRate (lanePoint (rowFor k n j) (observed k w.x w.y w.tr t) a g.distance i)

theorem laneRate_eq (k : Fin 3) (w : Sample n j) (t a : ℕ) (g : GoalSite) (i : Fin n) :
    laneRate k w t a g i = rate k a g (observed k w.x w.y w.tr t i == 0) := by
  simp only [laneRate,unitRate,lanePoint,rowFor,rate,unit,Nat.cast_pow,Nat.cast_ofNat]

theorem pair_pin_price (z : LocalFacts k t u μ p D w) (h : Legal k w.x w.y w.tr)
    (hj : j < 44) (lt : t < j) {l : Bool → Fin n}
    (e : atTime w.tr t = some (.inr l)) (b : Bool) :
    let g := if b = Event.turn w.x t then GoalSite.alternate else GoalSite.outer
    probability (w.cut k t u.H (l b)) ≤ probability (u.H (l b)) *
      (owed k w.x w.y w.tr t D (l b) * laneRate k w t (t+1) g (l b)) := by
  have hit : l b ∈ waiting w.tr (t+1) := waiting_iff.mpr ⟨l,b,e,rfl⟩
  have old := z.rest _ (h.inactive (mem_union_right _ hit))
  have time := z.core.counts.time (l b)
  have dist := pair_distance (Event.path k w.x) t b
  have de : (Event.path k w.x).dir t = Event.turn w.x t := rfl
  rw [de] at dist
  dsimp only
  rw [Sample.cut,if_neg (h.wait_off hit),if_pos hit,exact_pair_site h e,laneRate_eq]
  split <;> rename_i eq
  · rw [if_pos eq] at dist
    exact old.price (time.trans (Nat.le_succ _)) lt (by omega) dist
  · rw [if_neg eq] at dist
    exact old.price (time.trans (Nat.le_succ _)) lt (by omega) dist

theorem single_pin_price (z : LocalFacts k t u μ p D w) (h : Legal k w.x w.y w.tr)
    (hj : j < 44) (lt : t < j) {v : Bool} (e : atTime w.tr t = some (.inl (i,v))) :
    probability (w.cut k t u.H i) ≤ probability (u.H i) *
      (owed k w.x w.y w.tr t D i * (selection k w.x w.y w.tr t).raw (rowFor k n j) t
        (observed k w.x w.y w.tr t)) := by
  have hit : i ∈ singles w.tr t := singles_iff.mpr ⟨v,e⟩
  have old := z.rest _ (h.inactive (mem_union_left _ hit))
  have time := z.core.counts.time i
  let far := decide (¬central k w.x w.y i t)
  have dist := direct_distance (Event.path k w.x) t far
  have paid := old.price time lt.le (by omega) dist
  rw [←laneRate_eq k w t t _ i] at paid
  have touch : i ∈ touched k w.x w.y w.tr t := mem_union_right _ hit
  rw [Sample.cut,if_pos touch,(actual_service h e).1,pin_turn old.exposed time (by omega)]
  refine le_trans (mul_le_mul_of_nonneg_right paid (by norm_num)) ?_
  apply le_of_eq
  simp only [selection,e,Plan.raw,mul_assoc,←mul_div_assoc,mul_one]
  unfold laneRate far
  split <;> rfl

#print axioms pair_pin_price
#print axioms single_pin_price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
