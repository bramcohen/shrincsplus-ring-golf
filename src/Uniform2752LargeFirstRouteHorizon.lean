import Uniform2752LargeFirstHorizon
import Uniform2752LargeFirstWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Witness
open Contacts Contacts.Masks
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions loc)
variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ}

def tested (C : Finset L) (g : Fin n → L) (l : L) : Bool :=
  decide (l ∈ C ∨ ∃ j, g j = l)

theorem tested_region {a : L → End} {b : End} {g : Fin n → L}
    (cov : covers (fun l => supplies (a l) b) (home a b) g)
    (l : L) (hit : tested (home a b) g l = true) :
    (a l).x = b.x ∨ (a l).x ∈ regions b.x := by
  rcases of_decide_eq_true hit with h|⟨j,rfl⟩
  · exact Or.inl (mem_filter.mp h).2
  right
  apply loc (fun e => cov.2.1 j (mem_filter.mpr ⟨mem_univ _,e⟩))
  apply touchSupport
  apply affectsTouch
  obtain ⟨i,h⟩ := cov.2.2.1 j
  change supplies (a (g j)) b i at h
  unfold supplies at h
  split at h
  · exact Or.inr (Or.inl h)
  split at h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases h with r|x
  · exact Or.inl r
  exact Or.inr (Or.inr (Or.inr ⟨_,x⟩))

theorem transfer {a a' : L → End} {b : End} {C : Finset L} {g : Fin n → L}
    (cov : covers (fun l => supplies (a l) b) C g)
    (same : ∀ l, tested C g l = true → a' l = a l) :
    covers (fun l => supplies (a' l) b) C g := by
  have eq (j : Fin n) : a' (g j) = a (g j) :=
    same _ (decide_eq_true (Or.inr ⟨j,rfl⟩))
  refine ⟨cov.1,cov.2.1,fun j => ?_,fun i => ?_⟩
  · obtain ⟨i,h⟩ := cov.2.2.1 j
    exact ⟨i,by change supplies (a' (g j)) b i; rw [eq]; exact h⟩
  rcases cov.2.2.2 i with ⟨l,hl,h⟩|⟨j,h⟩
  · exact Or.inl ⟨l,hl,by change supplies (a' l) b i; rw [same l (decide_eq_true (Or.inl hl))]; exact h⟩
  exact Or.inr ⟨j,by change supplies (a' (g j)) b i; rw [eq]; exact h⟩

end Witness

namespace Refresh
open Contacts Contacts.Masks Witness Donor
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions)

theorem carry_witness {q n : ℕ} {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} (ok : realizes p A f)
    (dates : ∀ u ∈ A, datedSite w u)
    {a a' : Fin q → End} {b : End} {g : Fin n → Fin q}
    (site : ∀ l, (a l).x = p.pos l 44) (target : b.x = w.site 44)
    (cov : Witness.covers (fun l => supplies (a l) b) (home a b) g)
    (t : Fin q → Path)
    (same : ∀ l i, i ≤ Columns.horizon (tested (home a b) g l) → (t l).site i = p.pos l i)
    (ends : ∀ l, tested (home a b) g l = true → a' l = a l)
    (new : ∀ l, (a' l).x = (t l).site 44) :
    (∀ u : A, ((t (f u)).site u.val.1).val = u.val.2) ∧
      home a' b = home a b ∧ Witness.covers (fun l => supplies (a' l) b) (home a' b) g := by
  have sameHome : home a' b = home a b := by
    ext l
    have le : 44 ≤ Columns.horizon (tested (home a b) g l) := by
      unfold Columns.horizon
      split <;> decide
    simp only [home,mem_filter,mem_univ,true_and,new l,same l 44 le,site l]
  refine ⟨carry_labels ok dates (tested (home a b) g) ?_ t same,sameHome,?_⟩
  · intro l h
    rw [← site,← target]
    exact tested_region cov l h
  rw [sameHome]
  exact Witness.transfer cov ends

end Refresh

namespace Witness
open Contacts Contacts.Masks

variable {L : Type} [Fintype L] [DecidableEq L]

def outside (a : L → End) (b : End) (n : Fin 5) (g : Fin n.val → L) : ℚ :=
  if covers (fun l => supplies (a l) b) (home a b) g then 1 else 0

theorem outside_nonneg (a : L → End) (b : End) (n : Fin 5) (g : Fin n.val → L) :
    0 ≤ outside a b n g := by unfold outside; split <;> norm_num

theorem outside_total (a : L → End) (b : End) (x : ℚ) (hx : 0 ≤ x) :
    (if Guard a b then x else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → L, if covers (fun l => supplies (a l) b) (home a b) g
        then x else 0) / (n.val.factorial : ℚ) := by
  have h := guard_bound a b (outside a b) (outside_nonneg a b)
    (fun n g cov _ => by rw [outside,if_pos cov])
  have m := mul_le_mul_of_nonneg_right h hx
  simpa only [ind,quote,outside,sum_mul,div_mul_eq_mul_div,ite_mul,one_mul,zero_mul] using m

end Witness
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness
variable {q n : ℕ}

def assignmentTest (p : Tapes (Fin q)) (a : Fin q → End) (b : End)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q) :=
  realizes p A f ∧ home a b = C ∧ Witness.covers (fun l => supplies (a l) b) C g

def separatedTest (t : Fin q → Path) (a : Fin q → End) (b : End)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q) :=
  (∀ u : A, ((t (f u)).site u.val.1).val = u.val.2) ∧ home a b = C ∧
    Witness.covers (fun l => supplies (a l) b) C g

theorem assignment_transfer {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} {C : Finset (Fin q)} {g : Fin n → Fin q}
    {a a' : Fin q → End} {b : End}
    (dates : ∀ u ∈ A, datedSite w u)
    (site : ∀ l, (a l).x = p.pos l 44) (target : b.x = w.site 44)
    (t : Fin q → Path)
    (same : ∀ l i, i ≤ Columns.horizon (tested C g l) → (t l).site i = p.pos l i)
    (ends : ∀ l, tested C g l = true → a' l = a l)
    (new : ∀ l, (a' l).x = (t l).site 44)
    (ok : assignmentTest p a b A f C g) :
    separatedTest t a' b A f C g := by
  obtain ⟨hit,rfl,cov⟩ := ok
  obtain ⟨hit',home',cov'⟩ := carry_witness hit dates site target cov t same ends new
  exact ⟨hit',home',by rw [← home']; exact cov'⟩

end Refresh

namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

def paths45 (k : Fin 3) (t : Fin q → Tape45 (Event.width k)) :=
  fun l => walk45 (width45 k) (t l)

def columns45 (k : Fin 3) (t : Fin q → Tape45 (Event.width k)) (c : Fin q → Column) :=
  fun l => realize ((paths45 k t l).site 44) (c l)

theorem split_term (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if assignmentTest (Event.tapes k a) (Event.terminal k ∘ a)
        (Event.terminal k r) A f C g then F a else 0) ≤
      avg (fun t => avg (fun c => if separatedTest (paths45 k t) (columns45 k t c)
        (Event.terminal k r) A f C g then G t else 0)) := by
  refine Columns.compare k (tested C g) _ _ ?_
  intro a t c own pos dir ends
  by_cases ok : assignmentTest (Event.tapes k a) (Event.terminal k ∘ a)
      (Event.terminal k r) A f C g
  · have tr : separatedTest (paths45 k t) (columns45 k t c)
        (Event.terminal k r) A f C g :=
      assignment_transfer (p := Event.tapes k a) (a := Event.terminal k ∘ a)
        (w := Event.path k r) (a' := columns45 k t c) (b := Event.terminal k r)
        dates (fun _ => rfl) rfl (paths45 k t) pos ends (fun _ => rfl) ok
    rw [if_pos ok,if_pos tr]
    have lo (l : Fin q) : 44 ≤ Columns.horizon (tested C g l) := by
      unfold Columns.horizon
      split <;> decide
    exact bound a t own (fun l i hi => pos l i (hi.trans (lo l)))
      (fun l i hi => dir l i (lt_of_lt_of_le hi (lo l)))
  rw [if_neg ok]
  split
  · exact nonneg t
  exact le_rfl

end Refresh

namespace Refresh
open Contacts Contacts.Masks Witness

theorem grouped_avg {I X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [Fintype Y] [Fintype Z] (ix : X → I) (iy : Y → Z → I)
    (F : X → ℚ) (G : Y → Z → ℚ)
    (le : ∀ i, avg (fun x => if ix x = i then F x else 0) ≤
      avg (fun y => avg (fun z => if iy y z = i then G y z else 0))) :
    avg F ≤ avg (fun y => avg (G y)) := by
  have h := sum_le_sum (s := univ) (fun i _ => le i)
  unfold avg at h ⊢
  rw [← sum_div,sum_comm,← sum_div] at h
  conv_rhs at h =>
    arg 1
    rw [sum_comm]
    arg 2
    ext y
    rw [← sum_div]
  have swap (y : Y) :
      (∑ i, ∑ z, if iy y z = i then G y z else 0) = ∑ z, G y z := by
    rw [sum_comm]
    simp
  simpa only [swap,sum_ite_eq,mem_univ,if_true] using h

theorem strip_home {p : Prop} [Decidable p] {a b : Prop} [Decidable a]
    [Decidable b] (v : ℚ) :
    (if p then if a ∧ b then v else 0 else 0) =
      (if a ∧ p ∧ b then v else 0) := by
  by_cases h : p <;> simp [h]

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

theorem home_filter (i j : Finset (Fin q))
    (a : Prop) [Decidable a] (d : Fin q → Fin 4 → Prop) (g : Fin n → Fin q) (v : ℚ) :
    (if i = j then if a ∧ Witness.covers d i g then v else 0 else 0) =
      (if a ∧ i = j ∧ Witness.covers d j g then v else 0) := by
  by_cases h : i = j <;> simp [h]

theorem split_witness (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (g : Fin n → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Witness.covers (fun l => supplies (Event.terminal k (a l)) (Event.terminal k r))
          (home (Event.terminal k ∘ a) (Event.terminal k r)) g then F a else 0) ≤
      avg (fun t => avg (fun c => if
        (∀ u : A, ((paths45 k t (f u)).site u.val.1).val = u.val.2) ∧
        Witness.covers (fun l => supplies (columns45 k t c l) (Event.terminal k r))
          (home (columns45 k t c) (Event.terminal k r)) g then G t else 0)) := by
  refine grouped_avg (fun a : Bucket q => home (Event.terminal k ∘ a) (Event.terminal k r))
    (fun t c => home (columns45 k t c) (Event.terminal k r)) _ _ ?_
  intro C
  simp only [home_filter]
  have h := split_term k r A f C g dates F G nonneg bound
  unfold assignmentTest separatedTest at h
  convert h using 1
  · apply congrArg avg
    funext x
    congr 1
  · apply congrArg avg
    funext y
    apply congrArg avg
    funext z
    congr 1
end Refresh
namespace Refresh
open Contacts Contacts.Masks Witness
variable {q : ℕ}

theorem witness_average {X : Type} [Fintype X] (F : X → ℚ)
    (J : (n : Fin 5) → (Fin n.val → Fin q) → X → ℚ)
    (H : (n : Fin 5) → (Fin n.val → Fin q) → ℚ)
    (expand : ∀ x, F x ≤ ∑ n, (∑ g, J n g x) / (n.val.factorial : ℚ))
    (pay : ∀ n g, avg (J n g) ≤ H n g) :
    avg F ≤ ∑ n, (∑ g, H n g) / (n.val.factorial : ℚ) := by
  unfold avg at *
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun x _ => expand x) (by positivity)) ?_
  rw [sum_comm,sum_div]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_div,div_right_comm,sum_comm,sum_div]
  exact div_le_div_of_nonneg_right (sum_le_sum fun g _ => pay n g) (by positivity)

theorem guard_realizes (a : Fin q → End) (b : End) (p : Prop) [Decidable p]
    (x : ℚ) (hx : 0 ≤ x) :
    (if p ∧ Guard a b then x else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → Fin q, if p ∧
        Witness.covers (fun l => supplies (a l) b) (home a b) g then x else 0) /
        (n.val.factorial : ℚ) := by
  by_cases hp : p
  · simpa only [hp,true_and] using outside_total a b x hx
  simp [hp]

end Refresh
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

theorem split_guard (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (hf : ∀ a, 0 ≤ F a)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then F a else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → Fin q,
        avg (fun t => avg (fun c => if
          (∀ u : A, ((paths45 k t (f u)).site u.val.1).val = u.val.2) ∧
          Witness.covers (fun l => supplies (columns45 k t c l) (Event.terminal k r))
            (home (columns45 k t c) (Event.terminal k r)) g then G t else 0))) /
        (n.val.factorial : ℚ) := by
  refine witness_average (q := q) _ (fun _ g a =>
    if realizes (Event.tapes k a) A f ∧
        Witness.covers (fun l => supplies (Event.terminal k (a l)) (Event.terminal k r))
          (home (Event.terminal k ∘ a) (Event.terminal k r)) g then F a else 0) _ ?_ ?_
  · intro a
    exact guard_realizes _ _ _ _ (hf a)
  intro n g
  exact split_witness k r A f g dates F G nonneg bound
end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
open Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
variable {q j : ℕ}

theorem marker_before (f : FrameOf) {p p' : Tapes (Fin q)}
    (hj : j < 36) (h : ∀ l i, i ≤ 44 → p.pos l i = p'.pos l i)
    (i : ℕ) (hi : i ≤ 8) (x : ℤ) (l : Fin q) :
    f.marker p (j+1) i x l = f.marker p' (j+1) i x l := by
  unfold FrameOf.marker
  rw [h l (j+1+i) (by omega)]

theorem route_before (f : FrameOf) {p p' : Tapes (Fin q)}
    (hj : j < 36) (h : ∀ l i, i ≤ 44 → p.pos l i = p'.pos l i)
    (xs : List Arc) (n c : ℕ) :
    routePrice f p (j+1) xs n c = routePrice f p' (j+1) xs n c := by
  have occ : occupied f p (j+1) = occupied f p' (j+1) := by
    ext x
    simp only [occupied,mem_filter,mem_univ,true_and]
    exact exists_congr fun l => Iff.of_eq (marker_before f hj h _ (by omega) _ l)
  have cost : markerPrice f p (j+1) xs = markerPrice f p' (j+1) xs := by
    funext ys
    apply congrArg (assignments (q := q) xs ys)
    funext i l
    apply marker_before f hj h
    cases i <;> simp only [age] <;> omega
  unfold routePrice
  rw [occ,cost]

def selectedTapes (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool)
    (p : Tapes (Fin q)) (r : Ticket) : ℚ :=
  ∑ xs ∈ routes with triple xs = b,
    routePrice (firstFrame k r j) p (j+1) xs (P.len xs) (P.need xs)

theorem selected_before (P : Plan q) (k : Fin 3) (b : Bool) (a : Bucket q) (r : Ticket)
    {p : Tapes (Fin q)} (hj : j < 36)
    (h : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i) :
    selectedTapes P k j b p r = selected P k j b a r := by
  refine sum_congr rfl fun xs _ => ?_
  exact route_before _ (p' := Event.tapes k a) hj h _ _ _
namespace Refresh
open Contacts Paths Batch MiddleBand Ordering

def sameSite (p : Tapes (Fin q)) (w : Path) (z : Fin 11) (i : ℕ) :=
  univ.filter fun l => p.pos l (4*z.val+i) = w.site (4*z.val+i)

def tapeCounts (p : Tapes (Fin q)) (w : Path) (t : Timeline) :=
  ∀ z : Fin 11, (t.state z.castSucc).1.val = (sameSite p w z 0).card ∧
    (t.state z.succ).1.val = (sameSite p w z 4).card ∧
    (t.arrivals z).val = (freshSet (sameSite p w z)).card

theorem counts_before (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline)
    {p : Tapes (Fin q)} (h : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i) :
    tapeCounts p (Event.path k r) t ↔ counts k a r t := by
  apply forall_congr'
  intro z
  have same (i : ℕ) (hi : i ≤ 4) :
      sameSite p (Event.path k r) z i = active k a r z i := by
    ext l
    have mem : l ∈ active k a r z i ↔
        (Event.path k (a l)).site (4*z.val+i) = (Event.path k r).site (4*z.val+i) :=
      mem_filter.trans (and_iff_right (mem_univ _))
    rw [mem,sameSite,mem_filter,and_iff_right (mem_univ _),h l _ (by omega)]
  have hs : freshSet (sameSite p (Event.path k r) z) = freshSet (active k a r z) := by
    unfold freshSet
    apply biUnion_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  rw [same 0 (by decide),same 4 le_rfl,hs]

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
