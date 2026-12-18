import Uniform2754ChainBinsCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem listEq (xs : List Paired.Choice) (f : Paired.Choice → ℚ) :
    ∑ j : Fin xs.length, f (xs.get j) = (xs.map f).sum := by
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange xs.length).map (f ∘ xs.get)).sum = _
  rw [←List.map_map,List.map_get_finRange]

def contribution (c : Kind) (y : Prop) (x : Paired.Choice) :=
  if continues x ↔ y then weighted c True x else 0

theorem unitPrice (c : Kind) (v : ℚ) (rate : ∀ j, normalizedRate false false 0 c j = v)
    (rs : List Run) (on : ∀ r ∈ rs, r ≠ .dark) (y : Bool) :
    ((rs.map Paired.Choice.plain).map (contribution c (y=true))).sum =
    v * (copies rs y:ℚ) / 16 := by
  induction rs with
  | nil => simp [copies]
  | cons x xs ih =>
    have n := on x (by simp)
    have out (r : Paired.Choice) : output r = .center ↔ (r.shape.atSlot 3).live = true := by
      unfold output
      split_ifs <;> simp_all
    have e : continues (.plain x) ↔ (x.atSlot 3).live = true :=
      (and_iff_right (show (Paired.Choice.plain x).shape ≠ .dark from n)).trans (out _)
    have z : contribution c (y=true) (.plain x) =
        v * (if (x.atSlot 3).live = y then (x.atom 1).copies else 0:ℕ) / 16 := by
      simp only [contribution,e,weighted,Paired.Choice.shape,n,ne_eq,not_false_eq_true,
        iff_self,if_true,base,localCost,if_false,rate]
      cases y <;> cases h : (x.atSlot 3).live <;> simp
    rw [List.map_cons,List.map_cons,List.sum_cons,z,ih (fun r h => on r (by simp [h]))]
    unfold copies
    rw [List.map_cons,List.sum_cons,Nat.cast_add]
    ring

theorem follower (u b : ℕ) (y : Bool) :
    part u b .center True (y=true) = if y then 1/16 else 15/16 := by
  change (∑ j, contribution .center (y=true) ((choices u b .center).get j)) = _
  rw [listEq]
  rw [choices,if_pos rfl,unitPrice _ 1 (fun _ => rfl) rootRuns (by
    intro r h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp) y,initialCopies]
  cases y <;> norm_num

def yes (u b : ℕ) := (16-(2:ℚ)^(starts u b))/32768
def no (u b : ℕ) := 24*(4-(starts u b:ℚ))/32768 - yes u b

theorem arrival (u b : ℕ) {c : Kind} (e : c = .free ∨ c = .fresh ∨ c = .older)
    (y : Bool) : part u b c True (y=true) = if y then yes u b else no u b := by
  have n : c ≠ .center := by rcases e with rfl|rfl|rfl <;> decide
  have r : ∀ j, normalizedRate false false 0 c j = 1/4096 := by
    intro j; rcases e with rfl|rfl|rfl <;> simp [normalizedRate]
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  change (∑ j, contribution c (y=true) ((choices u b c).get j)) = _
  rw [listEq]
  rw [choices,if_neg n,List.map_cons,List.map_cons,List.sum_cons,
    show contribution c (y=true) (.plain .dark) = 0 by simp [contribution,weighted,Paired.Choice.shape],
    zero_add,unitPrice _ _ r _ (by
      intro x hx
      rcases List.mem_append.mp hx with a|a <;> exact (Frame.activeTraits a).1) y]
  rw [show ∀ x : ℚ, 1/4096*x/16=x/(16*4096) from fun _ => by ring]
  cases y
  · exact (survival _ h).2
  exact (survival _ h).1

theorem quietPart (u b : ℕ) {c : Kind} (h : c ≠ .center) (y : Bool) :
    part u b c False (y=true) = if y then 0 else 1 := by
  obtain ⟨j,hj,e⟩ := uniqueQuiet u b h
  change ((choices u b c).get j).shape = .dark at hj
  unfold part
  rw [sum_eq_single j]
  · cases y <;> simp only [continues,weighted,base,localCost,hj] <;> simp
  · intro x _ n
    have ne := mt (e x) n
    change ((choices u b c).get x).shape ≠ .dark at ne
    dsimp only
    split
    · exact if_neg (fun h => h.mp ne)
    rfl
  simp

#print axioms arrival
#print axioms follower
#print axioms quietPart
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
