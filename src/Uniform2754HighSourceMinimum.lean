import Uniform2754HighSourceSpan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
