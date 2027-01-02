import Uniform2752LargeFirstReadBoardArrays
import Uniform2752LargeFirstReadHeadLists
import Uniform2752InteriorBandSurcharges
import Uniform2752LargeFirstReadTagSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable {y : Bundle P}

theorem array_large (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (R : Finset Arc) (sub : R ⊆ y.1.toFinset) (ok : ∀ x ∈ R, Contacts.Sieve.Large.interior x) :
    ∃ src : Fin R.card → X, largeSites D y R ⊆ univ.image src ∧
      ∀ a x, excess loc (src x) a ≤ largeArray w j (loc a)
        (Contacts.Sieve.Large.age (Donor.headOrder R x).val) (Donor.headOrder R x).val.2 := by
  refine ⟨fun x => selectedLarge hy sub (Donor.headOrder R x),?_,?_⟩
  · rw [large_image hy sub]
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,rfl⟩ := (Donor.headOrder R).surjective x
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  intro a x
  rw [largeArray_arc _ _ _ _ (ok _ (Donor.headOrder R x).property)]
  exact le_of_eq (edge_large w j loc marks hy _ a)

theorem array_small (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (ok : ∀ i, inside (y.2 i)) :
    ∃ src : Fin (P.len y.1) → X, smallSites D y ⊆ univ.image src ∧
      ∀ a x, excess loc (src x) a ≤ smallArray w j (loc a) (y.2 x) := by
  refine ⟨atSmall hy,?_,?_⟩
  · rw [smallSites,dif_pos hy]
  intro a x
  rw [smallArray,if_pos (ok x),edge_small w j loc marks]
end

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable [Fintype F] [Fintype N] {y : Bundle P}

theorem array_direct (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (d : X → ℚ)
    (bound : ∀ a, ∑ x ∈ retained y.1.toFinset, arcEdge w j (loc a) x / Direct.surcharge x ≤ d a)
    (S : Finset X) :
    Donor.assignCost (excess loc) S (largeSites D y (retained y.1.toFinset)) ≤
      Sieve.Family.premium y.1.toFinset * ∏ a ∈ S, d a := by
  let R := retained y.1.toFinset
  have sub : R ⊆ y.1.toFinset := filter_subset _ _
  rw [large_image hy sub,Sieve.Family.premium,← prod_attach R]
  refine Donor.direct_image (excess loc) (excess_nn loc) S (selectedLarge hy sub)
    (selected_inj hy sub) (fun x => Direct.surcharge x.val) d
    (fun x => Direct.surcharge_ge x.val) ?_
  intro a _
  simp only [selectedLarge,edge_large w j loc marks]
  have eq := bound a
  rw [← sum_attach] at eq
  exact eq
end

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

theorem array_cost (k : Fin 3) (w : Path) (j r : ℕ)
    (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ z, p (mark z) ≤ ((r-earlier w j z : ℕ) : ℚ) / 2048)
    (y : Bundle P) (hy : y ∈ D) (live : firstLive P k j w y) :
    firstWeight P k j w 1 y * Donor.plain p (firstSites D y) * Sieve.Family.premium y.1.toFinset ≤
      (fallNat r (y.1.length + P.len y.1) : ℚ) / 2048^(y.1.length + P.len y.1) *
        Sieve.Family.premium y.1.toFinset * factor P y := by
  have pos : 0 ≤ Sieve.Family.premium y.1.toFinset := by
    unfold Sieve.Family.premium
    exact prod_nonneg fun x _ => zero_le_one.trans (Direct.surcharge_ge x)
  rw [firstWeight,if_pos live,one_mul,mul_assoc,mul_comm (factor P y)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (marker_falling w j r p nn cap y hy) pos) (factor_nn P y)
end

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable (P : Plan q) (k : Fin 3) (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)

def liveMenu (xs : List Arc) :=
  (Contacts.Sieve.Small.supported (P.len xs) univ).filter fun a => firstLive P k j w ⟨xs,a⟩

def liveLists :=
  L.filter fun xs => nearTag xs = z ∧ (liveMenu P k w j xs).Nonempty

local notation "A" => Finset.sigma (liveLists P k w j L z) (liveMenu P k w j)
local notation "U" => bundles P L z

theorem live_iff (y : Bundle P) : y ∈ A ↔ y ∈ U ∧ firstLive P k j w y := by
  constructor
  · intro hy
    obtain ⟨left,right⟩ := mem_sigma.mp hy
    obtain ⟨h,tag,_⟩ := mem_filter.mp left
    obtain ⟨a,b⟩ := mem_filter.mp right
    exact ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨h,tag⟩,a⟩,b⟩
  rintro ⟨mem,b⟩
  obtain ⟨left,a⟩ := mem_sigma.mp mem
  obtain ⟨h,tag⟩ := mem_filter.mp left
  have inside : y.2 ∈ liveMenu P k w j y.1 := mem_filter.mpr ⟨a,b⟩
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨h,tag,y.2,inside⟩,inside⟩

theorem live_sub : A ⊆ U :=
  fun y hy => ((live_iff P k w j L z y).mp hy).1

theorem live_off (y : Bundle P) (hy : y ∈ U) (out : y ∉ A) :
    firstWeight P k j w 1 y = 0 := by
  exact if_neg (fun h => out ((live_iff P k w j L z y).mpr ⟨hy,h⟩))
end

variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable (k : Fin 3) (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)

local notation "A" => Finset.sigma (liveLists P k w j L z) (liveMenu P k w j)
local notation "U" => bundles P L z

theorem live_data (xs : List Arc) (hx : xs ∈ liveLists P k w j L z) :
    xs ∈ L ∧ nearTag xs = z ∧ xs.length + P.len xs ≤ q ∧ ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val := by
  obtain ⟨hl,tag,a,ha⟩ := mem_filter.mp hx
  have live : firstLive P k j w ⟨xs,a⟩ := (mem_filter.mp ha).2
  have size := live.1
  rw [positions_card] at size
  exact ⟨hl,tag,size,start_age k w j live⟩

theorem live_info (y : Bundle P) (hy : y ∈ A) :
    y ∈ U ∧ firstLive P k j w y ∧ y.1 ∈ L ∧ ∀ i, inside (y.2 i) := by
  obtain ⟨mem,live⟩ := (live_iff P k w j L z y).mp hy
  have data := mem_sigma.mp mem
  exact ⟨mem,live,(mem_filter.mp data.1).1,(mem_filter.mp data.2).2⟩

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
