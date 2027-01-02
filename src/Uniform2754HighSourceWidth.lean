import Uniform2754HighSourceRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
def geometryBudget (k : Fin 3) (n i h : ℕ) :=
  ∑ m ∈ Icc 3 n, (templates h m).card * band k n i m

theorem countPatterns (k : Fin 3) (n i h : ℕ) (hi : i<44) (short : h≤10)
    (x : Ticket) :
    (∑ u ∈ (menu k n i h (by omega) x).image code, onePattern k x n i u) ≤
      geometryBudget k n i h := by
  let s := (menu k n i h (by omega) x).image code
  have regular (u : Pattern) (hu : u∈s) := patternRegular (k:=k) (n:=n) (i:=i) (h:=h)
    (x:=x) (by omega) u hu (Or.inl short)
  have images (u : Pattern) (hu : u∈s) : u.route.length ∈ Icc 3 n :=
    mem_Icc.mpr ⟨(regular u hu).2.2.2.1,(regular u hu).2.2.2.2.1⟩
  rw [←sum_fiberwise_of_maps_to images,geometryBudget]
  apply sum_le_sum
  intro m _
  let f := s.filter (fun u => u.route.length=m)
  have map (u : Pattern) (hu : u∈f) : u.route ∈ templates h m := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    rw [←b]
    exact (regular u a).2.2.2.2.2
  have inj : Set.InjOn Pattern.route ↑f := by
    intro u hu v hv e
    obtain ⟨a,b,c,_⟩ := regular u (mem_filter.mp hu).1
    obtain ⟨d,r,g,_⟩ := regular v (mem_filter.mp hv).1
    cases u;cases v;simp_all
  have bound : f.card ≤ (templates h m).card := card_le_card_of_injOn _ map inj
  have each (u : Pattern) (hu : u ∈ f) : onePattern k x n i u ≤ band k n i m := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    rw [←b]
    exact patternBound n k i hi x u (regular u a).2.1 (regular u a).2.2.1
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (bandNonneg _ _ _ _)

theorem numericBound (k : Fin 3) {n i h : ℕ} (hn : 0<n) (hi : i<44) (short : h≤10)
    (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ Load.unitCap k * geometryBudget k n i h := by
  refine (collapsedBound k hn hi (show h≤11 by omega) last).trans ?_
  unfold collapsed
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact (avgMono (countPatterns k n i h hi short)).trans_eq (avgConst _)
#print axioms numericBound
end

def wideAt (k : Fin 3) (i : ℕ) (g : List Cover.Tile) :=
  ∀ z ∈ g, 1024 < Event.width k * 2^(i+1+z.1)

def widthRoutes (k : Fin 3) (i h m : ℕ) :=
  (templates h m).filter (wideAt k i)

theorem menuWide (k : Fin 3) {n i h : ℕ} (hh : h≤11) (last : i+h≤44) (x : Ticket)
    (u : Pattern) (hu : u ∈ (menu k n i h hh x).image code) : wideAt k i u.route := by
  obtain ⟨xs,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨_,_,_,_,b,_,e⟩ := menuValid k n i h hh x xs hm
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have m := (Cover.Band.Trail.after _ e _ ha).1
  have t := m.1
  exact markerWide k i x (b a.key) a m.2.1 m.2.2.1 (by omega) m.2.2.2

def widthBudget (k : Fin 3) (n i h : ℕ) :=
  ∑ m ∈ Icc 3 n, (widthRoutes k i h m).card * band k n i m

theorem countWide (k : Fin 3) (n i h : ℕ) (hi : i<44) (short : h≤10)
    (last : i+h≤44) (x : Ticket) :
    (∑ u ∈ (menu k n i h (by omega) x).image code, onePattern k x n i u) ≤
      widthBudget k n i h := by
  let s := (menu k n i h (by omega) x).image code
  have regular (u : Pattern) (hu : u∈s) := patternRegular (k:=k) (n:=n) (i:=i) (h:=h)
    (x:=x) (by omega) u hu (Or.inl short)
  have images (u : Pattern) (hu : u∈s) : u.route.length ∈ Icc 3 n :=
    mem_Icc.mpr ⟨(regular u hu).2.2.2.1,(regular u hu).2.2.2.2.1⟩
  rw [←sum_fiberwise_of_maps_to images,widthBudget]
  apply sum_le_sum
  intro m _
  let f := s.filter (fun u => u.route.length=m)
  have map (u : Pattern) (hu : u∈f) : u.route ∈ widthRoutes k i h m := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    rw [←b]
    exact mem_filter.mpr ⟨(regular u a).2.2.2.2.2, menuWide k (n:=n) (i:=i) (h:=h) (by omega) last x u a⟩
  have inj : Set.InjOn Pattern.route ↑f := by
    intro u hu v hv e
    obtain ⟨a,b,c,_⟩ := regular u (mem_filter.mp hu).1
    obtain ⟨d,r,g,_⟩ := regular v (mem_filter.mp hv).1
    cases u;cases v;simp_all
  have bound : f.card ≤ (widthRoutes k i h m).card := card_le_card_of_injOn _ map inj
  have each (u : Pattern) (hu : u ∈ f) : onePattern k x n i u ≤ band k n i m := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    rw [←b]
    exact patternBound n k i hi x u (regular u a).2.1 (regular u a).2.2.1
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (bandNonneg _ _ _ _)

theorem widthBound (k : Fin 3) {n i h : ℕ} (hn : 0<n) (hi : i<44) (short : h≤10)
    (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ Load.unitCap k * widthBudget k n i h := by
  refine (collapsedBound k hn hi (show h≤11 by omega) last).trans ?_
  unfold collapsed
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact (avgMono (countWide k n i h hi short last)).trans_eq (avgConst _)
#print axioms widthBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
