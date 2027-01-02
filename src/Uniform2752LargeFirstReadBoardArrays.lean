import Uniform2752LargeFirstReadBoardEdges
import Uniform2752LargeFirstReadHeadIndexed
import Uniform2752InteriorBandAgeSum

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

theorem triple_cost (k : Fin 3) (w : Path) (j r : ℕ)
    (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ z, p (mark z) ≤ ((r-earlier w j z : ℕ) : ℚ) / 2048)
    (y : Bundle P) (hy : y ∈ D) (live : firstLive P k j w y)
    (len : y.1.length = 3) (nil : P.len y.1 = 0) :
    0 ≤ firstWeight P k j w 1 y * Donor.plain p (firstSites D y) ∧
    firstWeight P k j w 1 y * Donor.plain p (firstSites D y) ≤ (fallNat r 3 : ℚ) / 2048^3 := by
  letI : IsEmpty (Fin (P.len y.1)) := ⟨fun i => by have := i.isLt; omega⟩
  have one : firstWeight P k j w 1 y = 1 := by
    rw [firstWeight,if_pos live,one_mul]
    unfold factor listFee
    exact prod_of_isEmpty _
  rw [one,one_mul]
  refine ⟨prod_nonneg fun x _ => nn x,?_⟩
  have bound := marker_falling w j r p nn cap y hy
  rwa [len,nil,Nat.add_zero] at bound
end

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable {y : Bundle P}

theorem triple_sites (hy : y ∈ D) (nd : y.1.Nodup) (nil : P.len y.1 = 0) :
    (firstSites D y : Finset X) = univ.image (atLarge hy) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,rfl⟩ := mem_firstSites hy ha
    cases i with
    | inl i =>
      refine mem_image.mpr ⟨⟨y.1.get i,List.mem_toFinset.mpr (List.get_mem _ i)⟩,mem_univ _,?_⟩
      unfold atLarge
      rw [largeIndex_get _ nd]
    | inr i =>
      obtain ⟨x,_⟩ := small_onto y i
      have := x.isLt
      omega
  intro ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [firstSites,dif_pos hy]
  exact mem_image.mpr ⟨.inl (largeIndex y.1 x),mem_univ _,rfl⟩
end

section
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable [Fintype F] [Fintype N] {y : Bundle P}

def arcEdge (w : Path) (j : ℕ) (v : Interval) (x : Arc) :=
  firstEdge w j v x.1.val x.2.val

theorem triple_cap (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (nd : y.1.Nodup) (nil : P.len y.1 = 0)
    (d : X → ℚ) (bound : ∀ a, ∑ x ∈ y.1.toFinset, arcEdge w j (loc a) x ≤ d a)
    (S : Finset X) :
    Donor.assignCost (excess loc) S (firstSites D y) ≤ ∏ a ∈ S, d a := by
  rw [triple_sites hy nd nil]
  have cap (a : X) (_ : a ∈ S) : ∑ x : ↥y.1.toFinset, excess loc (atLarge hy x) a / (1 : ℚ) ≤ d a := by
    simp only [div_one,edge_large w j loc marks]
    have h := bound a
    rw [← sum_attach] at h
    exact h
  have step := Donor.direct_image (excess loc) (excess_nn loc) S (atLarge hy)
    (atLarge_inj hy) (fun _ => 1) d (fun _ => le_rfl) cap
  simpa only [prod_const_one,one_mul] using step
end

variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

def ageArc (g : Fin 3) (x : Fin 33) : Arc := (⟨3+g.val,by omega⟩,x)

def largeArray (w : Path) (j : ℕ) (v : Interval) (g : Fin 3) (x : Fin 33) :=
  if Contacts.Sieve.Large.interior (ageArc g x) then arcEdge w j v (ageArc g x) else 0

def smallArray (w : Path) (j : ℕ) (v : Interval) (x : Marker) :=
  if inside x then firstEdge w j v (6+x.1.val) x.2.val else 0

theorem largeArray_nn (w : Path) (j : ℕ) (v : Interval) (g : Fin 3) (x : Fin 33) :
    0 ≤ largeArray w j v g x := by
  unfold largeArray
  split
  · exact firstEdge_nn _ _ _ _ _
  exact le_rfl

theorem smallArray_nn (w : Path) (j : ℕ) (v : Interval) (x : Marker) :
    0 ≤ smallArray w j v x := by
  unfold smallArray
  split
  · exact firstEdge_nn _ _ _ _ _
  exact le_rfl

theorem largeArray_arc (w : Path) (j : ℕ) (v : Interval) (x : Arc) (hx : Contacts.Sieve.Large.interior x) :
    largeArray w j v (Contacts.Sieve.Large.age x) x.2 = arcEdge w j v x := by
  have eq : ageArc (Contacts.Sieve.Large.age x) x.2 = x := by
    refine Prod.ext ?_ rfl
    exact Fin.ext (Nat.add_sub_of_le hx.1)
  rw [largeArray,eq,if_pos hx]

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
