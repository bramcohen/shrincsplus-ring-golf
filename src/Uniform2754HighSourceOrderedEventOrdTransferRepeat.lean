import Uniform2754HighSourceOrderedEventOrdTransferConcrete

/-! When a parent has only one nonroot child, every hidden copy at
that parent must serve that child. Thus two hidden copies on the
path cannot disappear before the terminal cut. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)

theorem child_demand {x c : Site} {y z : RequestRow} (h : z ∈ takeChild R P t x c y) :
    c ∉ R (t+1) ∧ demand z = bump c (demand y) := by
  by_cases hr : c ∈ R (t+1)
  · simp [takeChild,hr] at h
  refine ⟨hr,?_⟩
  rw [takeChild,if_neg hr] at h
  rcases List.mem_append.mp h with h|h
  · split at h
    · contradiction
    · obtain rfl := List.mem_singleton.mp h
      exact demand_hide y c
  · split at h
    · split at h
      · contradiction
      next hm =>
        obtain rfl := List.mem_singleton.mp h
        exact demand_mark y c hm
    · contradiction

def Sole (i j : Site) := ∀ b, step i b ∉ R (t+1) → step i b = j

theorem fork_demand {i j : Site} (hs : Sole R t i j)
    {x : Site} {r : Bool} {y z : RequestRow} (hz : z ∈ takeFork R P t x r y) :
    demand y j + (if x = i ∧ r = true then 1 else 0) ≤ demand z j := by
  have h {b : Bool} {v w : RequestRow} (h : w ∈ takeChild R P t x (step x b) v) :
      demand v j + (if x = i ∧ r = true then 1 else 0) ≤ demand w j := by
    obtain ⟨hn,he⟩ := child_demand R P t h
    rw [he,bump]
    split
    next hx =>
      have := hs b (hx.1 ▸ hn)
      rw [hx.1,this,if_pos rfl]
      omega
    · split <;> omega
  simp only [takeFork,List.mem_append,List.mem_flatMap] at hz
  rcases hz with ((ha|ha)|ha)|⟨w,hw,hz⟩
  · split at ha
    · contradiction
    next hr =>
      obtain rfl := List.mem_singleton.mp ha
      simp [hr]
  · exact h ha
  · exact h ha
  · exact (h hw).trans ((Nat.le_add_right _ _).trans (h hz))

def requiredAt (i : Site) (s : List (Site × Bool)) :=
  (s.filter fun p => decide (p.1 = i ∧ p.2 = true)).length

theorem enum_demand {i j : Site} (hs : Sole R t i j)
    (s : List (Site × Bool)) {z : RequestRow} (hz : z ∈ enumerateRows R P t s) :
    requiredAt i s ≤ demand z j := by
  induction s generalizing z with
  | nil => simp [requiredAt]
  | cons p s ih =>
    obtain ⟨x,r⟩ := p
    rw [enumerateRows] at hz
    obtain ⟨w,hw,hz⟩ := List.mem_flatMap.mp hz
    have h := (Nat.add_le_add_right (ih hw) _).trans (fork_demand R P t hs hz)
    by_cases he : x = i ∧ r = true <;>
      simpa [requiredAt,he,List.filter_cons] using h

theorem required_slots (i : Site) (U : Slice) (x : RequestRow) :
    requiredAt i (slots U x) = x.hidden i := by
  have aux (s : List Site) (h : s.Nodup) :
      requiredAt i (s.flatMap fun j => List.replicate (x.hidden j) (j,true)) =
      if i ∈ s then x.hidden i else 0 := by
    induction s with
    | nil => simp [requiredAt]
    | cons j s ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
      specialize ih ht
      by_cases hj : j = i
      · subst j
        simp [requiredAt,hn] at ih ⊢
        exact ih
      · simp [requiredAt,hj,Ne.symm hj] at ih ⊢
        exact ih
  simpa [requiredAt,slots,List.filter_map,Function.comp_def] using
    aux (univ : Finset Site).toList (nodup_toList _)

theorem repeated {i j : Site} (hs : Sole R t i j) {x y : RequestRow}
    (hx : 2 ≤ x.hidden i) (h : y ∈ routes R P t x)
    (hp : ∀ c, (t+1,c) ∈ P ↔ c ∈ y.marks) : 2 ≤ y.hidden j := by
  have hd := enum_demand R P t hs (slots (R t) x) h
  rw [required_slots,demand] at hd
  by_cases hm : j ∈ y.marks
  · rw [if_pos hm,(route_separated R P t h hp).1.zero j (Or.inr hm)] at hd
    omega
  · rw [if_neg hm,zero_add] at hd
    exact hx.trans hd

#print axioms repeated
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
