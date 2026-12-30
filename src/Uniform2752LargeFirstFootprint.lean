import Uniform2752LargeFirstMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor Contacts.Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff
variable {q : ℕ}

def pickSites (w : Path) (s : ℕ) : Pick → Finset (ℕ × ℕ)
  | .inl false => {(s,siteD w s)}
  | .inl true => {(s+1,siteO w s)}
  | .inr (.inl A) => A.image fun k => tipKey w s (k.1.val,k.2.val)
  | .inr (.inr A) => A.image (tipKey w s)

theorem present_iff (p : Tapes (Fin q)) (w : Path) (s : ℕ) (m : Pick) :
    presentPick p w s m ↔ ∀ u ∈ pickSites w s m, occupied p u.1 u.2 := by
  rcases m with b|A|A
  · cases b <;> simp [pickSites,presentPick]
  · rw [pickSites,forall_mem_image]
    rfl
  rw [pickSites,forall_mem_image]
  rfl

def footprint (w : Path) (S : Finset ℕ) (a : S → Pick) :=
  univ.biUnion fun s : S => pickSites w s.val (a s)

def plans (w : Path) (S : Finset ℕ) (j : ℕ) (T : ℕ → Terms) :=
  Fintype.piFinset fun s : S => menu w j s.val (T s.val)

def pickCost (S : Finset ℕ) (K : Consts) (T : ℕ → Terms) (a : S → Pick) :=
  ∏ s : S, pricePick K (T s.val) (a s)

theorem paid_plans (p : Tapes (Fin q)) (w : Path) (S : Finset ℕ) (j : ℕ) (T : ℕ → Terms) :
    Fintype.piFinset (fun s : S => paidMenu p w j s.val (T s.val)) =
      (plans w S j T).filter (fun a => ∀ u ∈ footprint w S a, occupied p u.1 u.2) := by
  ext a
  rw [mem_filter,plans,Fintype.mem_piFinset,Fintype.mem_piFinset]
  simp only [paidMenu,mem_filter,present_iff]
  unfold footprint
  constructor
  · intro h
    refine ⟨fun s => (h s).1,fun u hu => ?_⟩
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hu
    exact (h s).2 u hs
  · rintro ⟨legal,hit⟩ s
    exact ⟨legal s,fun u hu => hit u (mem_biUnion.mpr ⟨s,mem_univ _,hu⟩)⟩

private theorem product_ge {I : Type} [Fintype I] (a : I → ℚ)
    (h : ∀ i, 1 ≤ a i) : 1 ≤ ∏ i, a i := by
  simpa only [prod_const_one] using
    (prod_le_prod (s := univ) (f := fun _ => (1:ℚ)) (g := a)
      (fun _ _ => zero_le_one) (fun i _ => h i))

theorem simultaneous (p : Tapes (Fin q)) (w : Path) (S : Finset ℕ) (j : ℕ)
    (K : Consts) (T : ℕ → Terms)
    (paid : ∀ s ∈ S, 1 ≤ ∑ m ∈ paidMenu p w j s (T s), pricePick K (T s) m) :
    1 ≤ ∑ a ∈ (plans w S j T).filter (fun a => ∀ u ∈ footprint w S a, occupied p u.1 u.2),
      pickCost S K T a := by
  rw [← paid_plans]
  unfold pickCost
  rw [← prod_univ_sum (fun s : S => paidMenu p w j s.val (T s.val))
    (fun s m => pricePick K (T s.val) m)]
  apply product_ge
  exact fun s => paid s.val s.property

end Refresh

#print axioms Refresh.present_iff
#print axioms Refresh.paid_plans
#print axioms Refresh.simultaneous
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
