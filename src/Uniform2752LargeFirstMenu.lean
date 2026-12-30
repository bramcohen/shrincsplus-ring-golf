import Uniform2752LargeFirstOrdinary
import Uniform2752LargeFirstTipPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
-- Use the tariff polynomials throughout FirstCover. The enclosing
-- Reentry namespace also has a structure named Terms.
abbrev Terms := Uniform2752InteriorBandTariff.Terms

namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff
variable {q : ℕ}

/-- Two direct choices and the two marker families. A slot's location
relative to j and 36 determines which marker family can be used. -/
abbrev Pick := Bool ⊕ (Finset Key ⊕ Tips)

def menu (w : Path) (j s : ℕ) (T : Terms) : Finset Pick :=
  insert (.inl false) (insert (.inl true)
    (if s < j then ∅ else if s < 36 then
      (Later.family id (retainedPool s) T).image (fun A => .inr (.inl A))
    else (complete w s).image (fun A => .inr (.inr A))))

def pricePick (K : Consts) (T : Terms) : Pick → ℚ
  | .inl _ => 1
  | .inr (.inl A) => Later.coeff K.weight T (Later.shape id A)
  | .inr (.inr _) => 1

def presentPick (p : Tapes (Fin q)) (w : Path) (s : ℕ) : Pick → Prop
  | .inl false => occupied p s (siteD w s)
  | .inl true => occupied p (s+1) (siteO w s)
  | .inr (.inl A) => ∀ k ∈ A, atCell p w s k
  | .inr (.inr A) => ∀ k ∈ A, found p w s k

theorem pricePick_nonneg (K : Consts) (T : Terms) (m : Pick) :
    0 ≤ pricePick K T m := by
  rcases m with b|A|A
  · exact zero_le_one
  · exact Later.coeff_nonneg _ _ _
  exact zero_le_one

def paidMenu (p : Tapes (Fin q)) (w : Path) (j s : ℕ) (T : Terms) :=
  (menu w j s T).filter (presentPick p w s)

theorem paid_one {p : Tapes (Fin q)} {w : Path} {j s : ℕ} {K : Consts} {T : Terms}
    {m : Pick} (mem : m ∈ menu w j s T) (here : presentPick p w s m)
    (one : pricePick K T m = 1) :
    1 ≤ ∑ a ∈ paidMenu p w j s T, pricePick K T a := by
  exact one.ge.trans (single_le_sum (f := pricePick K T) (s := paidMenu p w j s T)
    (fun a _ => pricePick_nonneg K T a) (mem_filter.mpr ⟨mem,here⟩))

theorem paid_cover {p : Tapes (Fin q)} {w : Path} {j s : ℕ} {K : Consts} {T : Terms}
    (live : s < 44) (diff : s ≠ j) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (ordinary : s < 36 → j < s → ¬occupied p s (siteD w s) →
      ¬occupied p (s+1) (siteO w s) →
      1 ≤ ∑ A ∈ (Later.family id (retainedPool s) T).filter (fun A => ∀ k ∈ A, atCell p w s k),
        Later.coeff K.weight T (Later.shape id A)) :
    1 ≤ ∑ a ∈ paidMenu p w j s T, pricePick K T a := by
  by_cases hd : occupied p s (siteD w s)
  · exact paid_one (m := .inl false) (by simp [menu]) hd rfl
  by_cases ho : occupied p (s+1) (siteO w s)
  · exact paid_one (m := .inl true) (by simp [menu]) ho rfl
  obtain ⟨lt,A,ha,h⟩ := complete_cover (charge_of_request live diff need center) hd ho
  by_cases early : s < 36
  · let F := (Later.family id (retainedPool s) T).filter (fun B => ∀ k ∈ B, atCell p w s k)
    let k : Finset Key → Pick := fun B => .inr (.inl B)
    have sub : F.image k ⊆ paidMenu p w j s T := by
      intro m hm
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hm
      rw [paidMenu,menu,if_neg (not_lt.mpr lt.le),if_pos early]
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
        (mem_image.mpr ⟨B,(mem_filter.mp hb).1,rfl⟩)),(mem_filter.mp hb).2⟩
    refine (ordinary early lt hd ho).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => pricePick_nonneg K T a))
    rw [sum_image (show Set.InjOn k F from fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e))]
    exact le_rfl
  refine paid_one (m := .inr (.inr A)) ?_ h rfl
  rw [menu,if_neg (not_lt.mpr lt.le),if_neg early]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨A,ha,rfl⟩))

end Refresh

#print axioms Refresh.pricePick_nonneg
#print axioms Refresh.paid_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
