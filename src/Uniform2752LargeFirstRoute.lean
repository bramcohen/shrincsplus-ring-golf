import Uniform2752LargeFirstChoices
import Alias29ContactsMarkDistinct
import Uniform2752LargeFirstBooks
import Alias29ContactsDeepSplit
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
noncomputable section
open Finset Large
open scoped Classical
set_option autoImplicit false

abbrev Pick (xs : List Arc) (ys : List Marker) := Fin xs.length ⊕ Fin ys.length

def pickAge (xs : List Arc) (ys : List Marker) : Pick xs ys → ℕ
  | .inl i => (xs.get i).1.val
  | .inr i => 6 + (ys.get i).1.val

def coordX (xs : List Arc) (ys : List Marker) : Pick xs ys → ℤ
  | .inl i => (xs.get i).2.val
  | .inr i => (ys.get i).2.val

theorem pick_inj {xs : List Arc} {ys : List Marker} (hx : xs.Nodup) (hy : ys.Nodup) :
    Function.Injective (fun i => (pickAge xs ys i, coordX xs ys i)) := by
  intro i j he
  have a := congrArg Prod.fst he
  have b := congrArg Prod.snd he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [pickAge,coordX] at a b
      exact congrArg Sum.inl (hx.get_inj_iff.mp (Prod.ext (Fin.ext a) (Fin.ext (by omega))))
    | inr j => simp only [pickAge] at a; omega
  | inr i =>
    cases j with
    | inl j => simp only [pickAge] at a; omega
    | inr j =>
      simp only [pickAge,coordX] at a b
      exact congrArg Sum.inr (hy.get_inj_iff.mp (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem pick_size {q : ℕ} {xs : List Arc} {ys : List Marker}
    (e : Pick xs ys ↪ Fin q) : xs.length + ys.length ≤ q := by
  simpa [Pick] using Fintype.card_le_of_injective e e.injective

theorem pick_labels {q t : ℕ} {p : Tapes (Fin q)} {f : FrameOf}
    {xs : List Arc} {ys : List Marker} (hx : Enumerated xs)
    (sub : xs.toFinset ⊆ pool f p t) (hy : ys.Nodup)
    (hit : ∀ x ∈ ys, x ∈ occupied f p t) :
    ∃ e : Pick xs ys ↪ Fin q, ∀ i, f.marker p t (pickAge xs ys i) (coordX xs ys i) (e i) := by
  have nd : xs.Nodup := hx.increasing.imp (fun {x y} h eq => by subst y; exact lt_irrefl _ h.1)
  have mark : ∀ i, ∃ l, f.marker p t (pickAge xs ys i) (coordX xs ys i) l := by
    rintro (i|i)
    · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (sub (List.mem_toFinset.mpr (xs.get_mem i)))).2
    · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hit _ (ys.get_mem i))).2
  choose lbl h using mark
  have lim : ∀ i, pickAge xs ys i ≤ 9 := by rintro (i|i) <;> simp only [pickAge] <;> omega
  exact ⟨⟨lbl,FrameOf.injectiveMarks _ _ _ h lim (pick_inj nd hy)⟩,h⟩
end
noncomputable section
open Finset Large Reentry Reentry.LargePort.FirstCover
open Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8500

def assignments {q : ℕ} (xs : List Arc) (ys : List Marker) (ok : Pick xs ys → Fin q → Prop) : ℚ :=
  if xs.length + ys.length ≤ q then
    ∑ e : Pick xs ys ↪ Fin q, if ∀ i, ok i (e i) then (1:ℚ) else 0
  else 0

theorem assignments_ge {q : ℕ} {xs : List Arc} {ys : List Marker}
    (ok : Pick xs ys → Fin q → Prop) (e : Pick xs ys ↪ Fin q) (he : ∀ i, ok i (e i)) :
    1 ≤ assignments xs ys ok := by
  rw [assignments,if_pos (pick_size e)]
  let a := fun f : Pick xs ys ↪ Fin q => if ∀ i, ok i (f i) then (1:ℚ) else 0
  have ha : a e = 1 := if_pos he
  exact ha.ge.trans (single_le_sum (f := a) (fun i _ => by unfold a; split <;> norm_num) (mem_univ e))

def markerPrice {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)
    (xs : List Arc) (ys : List Marker) : ℚ :=
  assignments xs ys (fun i l => f.marker p t (pickAge xs ys i) (coordX xs ys i) l)

def routePrice {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)
    (xs : List Arc) (n c : ℕ) : ℚ :=
  choices (fun x => (part (gaps xs.toFinset) x).card) n c (occupied f p t)
    (markerPrice f p t xs)

/-- On every actual First draw a single enumerated route pays at least one.
Any legal length and demand work on that same route, including zero for triples. -/
theorem deep_route {q j : ℕ} (lo : 29 ≤ q) (hi : q ≤ 45) (hj : j < 36)
    {k : Fin 3} {a : Bucket q} {r : Ticket} (deep : deepAt j k q a r) :
    ∃ xs, Enumerated xs ∧
      (xs ∈ triples ↔ xs.length = 3 ∧ ∀ i ∈ range 128, i ∈ covered xs.toFinset) ∧
      ∀ n c : ℕ, c ≤ windowDemand (FirstBooks.C q) xs.toFinset - 4 * eta (gaps xs.toFinset) →
        (n = 0 ∨ 8*(n-1) < c) →
        1 ≤ routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs n c := by
  let f := firstFrame k r j
  let p := Event.tapes k a
  have miss := deep.2.2.1
  have joined : Joined p (46-(j+1)) (j+1) f.site := by
    rw [show 46-(j+1) = 45-j by omega]
    exact (deep.1.1 j deep.2.1).resolve_right (fun h => miss (Or.inr h))
  have unseen : ¬ Visited p (j+1) f.site := fun h => miss (Or.inl h)
  have site : f.site = Sibling (Event.path k r) j := rfl
  obtain ⟨xs,hxs,sub,eq,tr⟩ := Large.route site deep.2.2.2.1
  refine ⟨xs,hxs,tr,?_⟩
  intro n c budget legal
  obtain ⟨known,fit⟩ := FirstBooks.verified q lo hi p
  have fits : fitsWindow (FirstBooks.K q) (FirstBooks.C q) (Fintype.card (Fin q)) j := by
    rw [Fintype.card_fin]
    exact fit j hj
  refine window_choices j hj joined unseen _ _ known fits eq n c budget legal
    (markerPrice f p (j+1) xs) ?_
  intro ys _ nd hit
  obtain ⟨e,he⟩ := pick_labels hxs sub nd hit
  exact assignments_ge _ e he
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
