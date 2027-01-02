import Uniform2752LargeFirstCharge
import Uniform2752InteriorBandOccupied
import Uniform2752LargeSweepCover
import Uniform2752InteriorBandActual
import Uniform2752LargeFirstTipPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor
variable {q : ℕ}

/-- Only the direction of each center matters here. The constant
digits witness that no center resolves the slot. -/
theorem request_valid {p : Tapes (Fin q)} {w : Path} {j s : ℕ}
    (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s)) :
    Valid p w (fun _ _ => 0) (fun _ => 1) s ∧
    Cover.Unres p w (fun _ _ => 0) (fun _ => 1) s ∧
    ¬ Visited p s (Cover.siteD w s) ∧ ¬ Visited p (s+1) (Cover.siteO w s) := by
  rw [request,if_neg (not_lt.mpr after.le),if_neg after.ne'] at need
  refine ⟨Or.inl (need.resolve_left ?_),?_,?_,?_⟩
  · rintro ⟨l,h,b,e⟩
    exact noD ⟨l,other_parent h e⟩
  · rintro ⟨l,h,n|lt⟩
    · exact n (center l h)
    exact (by decide : ¬ (1:ℕ) ≤ 0) lt
  · rintro ⟨l,e⟩
    exact noD ⟨l,congrArg Fin.val e⟩
  · rintro ⟨l,e⟩
    exact noO ⟨l,(congrArg Fin.val e).trans (other_O w s)⟩

def frame (w : Path) (s : ℕ) : FrameOf := ⟨outer w s,false⟩

theorem marker_value {p : Tapes (Fin q)} {w : Path} {s i x : ℕ} {l : Fin q}
    (h : (frame w s).marker p (s+2) i x l) :
    (p.pos l (s+2+i)).val = markerSite w s i x := by
  have eq : ((p.pos l (s+2+i)).val - (2:ℤ)^i*(outer w s).val) % 2049 =
      (1024+(x:ℤ)) % 2049 := h.2.2
  rw [outer_val] at eq
  have shift := congrArg (fun a : ℤ => (a + (2:ℤ)^i*outerChild w s) % 2049) eq
  simp only [Int.emod_add_emod,sub_add_cancel] at shift
  rw [show 1024+(x:ℤ)+2^i*outerChild w s =
      (outerChild w s:ℤ)*2^i+1024+x by ring] at shift
  have z : (p.pos l (s+2+i)).val % 2049 = markerSite w s i x := by
    unfold markerSite
    exact_mod_cast shift
  rwa [Nat.mod_eq_of_lt (p.pos l (s+2+i)).isLt] at z

end Refresh

namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
variable {q : ℕ}

/-- The depth-eight grid witnesses may be read from positions only.
The two excluded age-seven endpoints at slot 35 stay excluded. -/
theorem grid_request {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d) :
    ∃ U : Finset Key,
      (Wave.coverage q z u d).getD s 0 ≤ (U.biUnion Later.Grid.segment).card ∧
      ∀ k ∈ U, k.2.val ≤ 2^k.1.val ∧ ¬ Later.Grid.removed s k ∧
        occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val) := by
  obtain ⟨ok,un,nd,no⟩ := request_valid after need center noD noO
  refine ⟨Later.Grid.occupied (frame w s) p s,
    Cover.occupied_coverage p w _ _ s early ok un nd no (frame w s) rfl vz book,?_⟩
  intro k hk
  obtain ⟨⟨small,l,here⟩,keep⟩ := (mem_filter.mp hk).2
  exact ⟨small,keep,l,marker_value here⟩

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Invalid and omitted cells remain in the index type with zero weight. -/
def cellWeight (valid : X → Prop) (cells : X → Finset ℕ) (x : X) : ℚ :=
  if valid x then (cells x).card else 0

def cellMarkers (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ) : Donor.Markers X where
  big := univ.filter fun x => valid x ∧ cut ≤ (cells x).card
  small := univ.filter fun x => ¬ (valid x ∧ cut ≤ (cells x).card)
  weight := cellWeight valid cells
  full := by simp

theorem cell_nonneg (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ) (x : X) :
    0 ≤ (cellMarkers valid cells cut).weight x := by
  change 0 ≤ cellWeight valid cells x
  unfold cellWeight
  split <;> positivity

theorem cell_event (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ)
    (T : Finset X) (ok : ∀ x ∈ T, valid x) (n : ℕ)
    (enough : n ≤ (T.biUnion cells).card) :
    let M := cellMarkers valid cells cut
    (M.big ∩ T).Nonempty ∨ (n : ℚ) ≤ ∑ x ∈ T ∩ M.small, M.weight x := by
  intro M
  by_cases hit : (M.big ∩ T).Nonempty
  · exact Or.inl hit
  right
  have sub : T ⊆ M.small :=
    fun x hx => M.full x fun e => hit ⟨x,mem_inter.mpr ⟨e,hx⟩⟩
  rw [inter_eq_left.mpr sub]
  have bound := enough.trans (card_biUnion_le)
  calc
    (n : ℚ) ≤ ∑ x ∈ T, ((cells x).card : ℚ) := by exact_mod_cast bound
    _ = _ := sum_congr rfl fun x hx => (if_pos (ok x hx) :
      cellWeight valid cells x = _).symm

end Refresh

namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
variable {q : ℕ}

def retainedCell (s : ℕ) (k : Key) :=
  k.2.val ≤ 2^k.1.val ∧ ¬ Later.Grid.removed s k

def gridMarkers (s cut : ℕ) := cellMarkers (retainedCell s) Later.Grid.segment cut

theorem grid_cover {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (n cut degree : ℕ) (pos : 0 < n) (cap : n ≤ (Wave.coverage q z u d).getD s 0) :
    ∃ T : Finset Key, (∀ k ∈ T, retainedCell s k ∧
        occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val)) ∧
      1 ≤ ∑ A ∈ T.powerset, (gridMarkers s cut).coeff n degree A := by
  obtain ⟨T,enough,h⟩ := grid_request early after need center noD noO vz book
  have valid : ∀ k ∈ T, retainedCell s k := fun k hk => ⟨(h k hk).1,(h k hk).2.1⟩
  refine ⟨T,fun k hk => ⟨valid k hk,(h k hk).2.2⟩,?_⟩
  exact (gridMarkers s cut).cover n degree T (by positivity)
    (cell_nonneg (retainedCell s) Later.Grid.segment cut)
    (cell_event (retainedCell s) Later.Grid.segment cut T valid n (cap.trans enough))

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff
variable {q : ℕ}

def retainedPool (s : ℕ) := univ.filter (retainedCell s)

def atCell (p : Tapes (Fin q)) (w : Path) (s : ℕ) (k : Key) :=
  occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val)

/-- At a slot after the first, transfer the actual occupied cells
to the antichain polynomial used by the first-slot schedule. -/
theorem ordinary_cover {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    let T := polynomial K q ((Wave.coverage q z u d).getD s 0)
    1 ≤ ∑ A ∈ (Later.family id (retainedPool s) T).filter (fun A => ∀ k ∈ A, atCell p w s k),
      Later.coeff K.weight T (Later.shape id A) := by
  intro T
  obtain ⟨U,enough,h⟩ := grid_request early after need center noD noO vz book
  have sub : U ⊆ retainedPool s := fun k hk =>
    mem_filter.mpr ⟨mem_univ _,(h k hk).1,(h k hk).2.1⟩
  have ok : ∀ k ∈ retainedPool s, Later.Grid.valid (id k) :=
    fun k hk => (mem_filter.mp hk).2.1
  refine (Later.actual_cover id (retainedPool s) ok (fun _ _ _ _ e => e) K q _
    hu check U sub enough).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro A ha
    obtain ⟨mem,hU⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem,fun k hk => (h k (hU hk)).2.2⟩
  exact fun _ _ _ => Later.coeff_nonneg _ _ _

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
