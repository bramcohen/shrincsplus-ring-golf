import Uniform2754HighSourceSpan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
def minAge (k : Fin 3) (i : ℕ) := 6-k.val-i

theorem ageFloor (k : Fin 3) (i j : ℕ) (h : 1024 < Event.width k * 2^(i+1+j)) :
    minAge k i ≤ j := by
  by_contra! lt
  unfold minAge at lt
  unfold Event.width at h
  rw [mul_assoc,←pow_add] at h
  have : (2:ℕ)^(k.val+(i+1+j)) ≤ 2^6 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem menuMin (k : Fin 3) {n i h : ℕ} (hh : h≤11) (last : i+h≤44) (x : Ticket)
    (u : Pattern) (hu : u ∈ (menu k n i h hh x).image code) :
    2^minAge k i < u.route.length := by
  have w := menuWide k hh last x u hu
  obtain ⟨xs,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨_,_,_,_,b,_,e⟩ := menuValid k n i h hh x xs hm
  simp only [code,List.length_map]
  exact minSpan e rfl (fun z hz => ageFloor k i z.i
    (w (Cover.forget z) (List.mem_map.mpr ⟨z,hz,rfl⟩)))

theorem wholeNeeds (k : Fin 3) {n i h : ℕ} (hh : h≤10) (last : i+h≤44)
    {b : Bucket n} {x : Ticket} (e : whole i h k n b x) : 2^minAge k i < n := by
  have ha : h≤11 := by omega
  let xs := selected k n i h ha x b
  have u : code xs ∈ (menu k n i h ha x).image code :=
    mem_image.mpr ⟨_,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩,rfl⟩
  exact (menuMin k ha last x _ u).trans_le
    (patternRegular ha _ u (Or.inl hh)).2.2.2.2.1

theorem wholeZero (k : Fin 3) {n i h : ℕ} (hh : h≤10) (last : i+h≤44)
    (small : n ≤ 2^minAge k i) : occurrenceCost (whole i h) k n = 0 := by
  have no (b : Bucket n) (x : Ticket) : ¬whole i h k n b x :=
    fun e => (not_lt_of_ge small) (wholeNeeds k hh last e)
  simp [occurrenceCost,Masks.ind,no,avgConst]
#print axioms wholeZero
end

def minimumBudget (k : Fin 3) (n i h : ℕ) :=
  ∑ m ∈ Icc (max 3 (2^minAge k i + 1)) n, (widthRoutes k i h m).card * band k n i m

theorem countMinimum (k : Fin 3) (n i h : ℕ) (hi : i<44) (short : h≤10)
    (last : i+h≤44) (x : Ticket) :
    (∑ u ∈ (menu k n i h (by omega) x).image code, onePattern k x n i u) ≤
      minimumBudget k n i h := by
  let s := (menu k n i h (by omega) x).image code
  have regular (u : Pattern) (hu : u∈s) := patternRegular (k:=k) (n:=n) (i:=i) (h:=h)
    (x:=x) (by omega) u hu (Or.inl short)
  have images (u : Pattern) (hu : u∈s) : u.route.length ∈ Icc (max 3 (2^minAge k i + 1)) n :=
    mem_Icc.mpr ⟨max_le (regular u hu).2.2.2.1 (menuMin k (h:=h) (i:=i) (n:=n) (by omega) last x u hu),(regular u hu).2.2.2.2.1⟩
  rw [←sum_fiberwise_of_maps_to images,minimumBudget]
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

theorem minimumBound (k : Fin 3) {n i h : ℕ} (hn : 0<n) (hi : i<44) (short : h≤10)
    (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ Load.unitCap k * minimumBudget k n i h := by
  refine (collapsedBound k hn hi (show h≤11 by omega) last).trans ?_
  unfold collapsed
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact (avgMono (countMinimum k n i h hi short last)).trans_eq (avgConst _)
#print axioms minimumBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
