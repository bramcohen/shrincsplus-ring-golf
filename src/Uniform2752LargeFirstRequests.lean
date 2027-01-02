import Uniform2752LargeFirstJoint
import Alias29ContactsDraw
import Uniform2752LargeFirstOwners
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh

variable {B L : Type} {I X : B → Type}

abbrev Pool (L : Type) (X : B → Type) := L → (b : B) → X b
abbrev Slice (I X : B → Type) := (b : B) → I b → X b

def select (g : ∀ b, I b → L) (a : Pool L X) : Slice I X :=
  fun b i => a (g b i) b

def insertAt (g : ∀ b, I b → L) (a : Pool L X) (v : Slice I X) : Pool L X :=
  fun l b => if h : ∃ i, g b i = l then v b h.choose else a l b

theorem read_insert (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (a : Pool L X) (v : Slice I X) : select g (insertAt g a v) = v := by
  funext b i
  have h : ∃ j, g b j = g b i := ⟨i,rfl⟩
  rw [select,insertAt,dif_pos h,inj b h.choose_spec]

def swap (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b)) :
    (Pool L X × Slice I X) ≃ (Pool L X × Slice I X) :=
  let s : (Pool L X × Slice I X) → (Pool L X × Slice I X) :=
    fun x => (insertAt g x.1 x.2,select g x.1)
  have h : Function.Involutive s := by
    rintro ⟨a,v⟩
    apply Prod.ext
    · funext l b
      change insertAt g (insertAt g a v) (select g a) l b = a l b
      unfold insertAt
      split
      · next e => exact congrArg (fun x => a x b) e.choose_spec
      · rfl
    · exact read_insert g inj a v
  ⟨s,s,h,h⟩

variable [DecidableEq B] [DecidableEq L] [∀ b, DecidableEq (I b)] [Fintype B] [Fintype L] [∀ b, Fintype (I b)] [∀ b, Fintype (X b)]

theorem exchange (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (F : Pool L X → Slice I X → ℚ)
    (stable : ∀ a v w, F (insertAt g a v) w = F a w) :
    (∑ a, F a (select g a)) * (Fintype.card (Slice I X) : ℚ) =
      ∑ a, ∑ w, F a w := by
  have eq := Equiv.sum_comp (swap (X := X) g inj)
    (fun x => F x.1 x.2)
  simp only [Fintype.sum_prod_type,swap,Equiv.coe_fn_mk,stable,sum_const,nsmul_eq_mul,
    ← mul_sum] at eq
  rw [mul_comm]
  exact eq

end Refresh

namespace Refresh

variable {B L : Type} {I X : B → Type}
  [DecidableEq B] [DecidableEq L] [∀ b, DecidableEq (I b)] [Fintype B] [Fintype L] [∀ b, Fintype (I b)] [∀ b, Fintype (X b)]

theorem uniform (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (F : Slice I X → ℚ) :
    (∑ a, F (select g a)) * (Fintype.card (Slice I X) : ℚ) =
      (Fintype.card (Pool L X) : ℚ) * ∑ w, F w := by
  have h := exchange g inj (fun _ w => F w) (fun _ _ _ => rfl)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using h

abbrev Group (S : B → Finset L) (b : B) := Option ↥(S b)
def label (S : B → Finset L) (b : B) (i : Group S b) := i.map Subtype.val

omit [DecidableEq B] [DecidableEq L] [Fintype B] [Fintype L] in
theorem distinct (S : B → Finset L) (b : B) : Function.Injective (label S b) := by
  rintro (_|x) (_|y) h <;> simp [label] at h ⊢
  exact h

omit [Fintype L] in
theorem size (S : B → Finset L) (X : B → Type) [∀ b, Fintype (X b)] :
    Fintype.card (Slice (Group S) X) = ∏ b, Fintype.card (X b) ^ ((S b).card + 1) := by
  rw [Fintype.card_pi]
  simp only [Group,Fintype.card_fun,Fintype.card_option,Fintype.card_coe]

theorem grouped (S : B → Finset L) (F : Slice (Group S) X → ℚ) :
    (∑ a, F (select (label S) a)) *
      ((∏ b, Fintype.card (X b) ^ ((S b).card + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option L) X) : ℚ) * ∑ w, F w := by
  rw [← size S X]
  exact uniform (label S) (distinct S) F

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering MiddleBand
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def participants (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11) :=
  carrier (active k a r z)

theorem participant_count (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11) :
    (participants k a r z).card =
      incoming (MiddleBand.physical k q) a r z + arrivals11 (MiddleBand.physical k q) a r z := by
  have dis := separate (active k a r z) (central_run
    (fun l => Event.path k (a l)) (Event.path k r) (4*z.val))
  rw [participants,carrier,card_union_of_disjoint dis,incoming_eq,arrivals11_eq]
  rfl

abbrev Ranks (z : Fin 11) := Fin (Paths.radix z.val)

theorem rank_average (k : Fin 3) (a : Bucket q) (r : Ticket)
    (F : Slice (Group (participants k a r)) Ranks → ℚ) :
    (∑ v, F (select (label (participants k a r)) v)) *
      ((∏ z : Fin 11, Paths.radix z.val ^ (incoming (MiddleBand.physical k q) a r z +
        arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) * ∑ w, F w := by
  simpa only [Ranks,Fintype.card_fin,participant_count] using grouped (participants k a r) F

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)

def rerank (k : Fin 3) (x : Ticket) (v : Vector11) :=
  (draw k).symm ((draw k x).1,v,(draw k x).2.2)

theorem draw_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    draw k (rerank k x v) = ((draw k x).1,v,(draw k x).2.2) :=
  (draw k).apply_symm_apply _

theorem rank_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    (Paths.splitRanks (rerank k x v).2).1 = v :=
  congrArg (fun y => y.2.1) (draw_rerank k x v)

theorem same_core (k : Fin 3) (x : Ticket) (v : Vector11) :
    (draw k (rerank k x v)).1 = (draw k x).1 := by rw [draw_rerank]

theorem site_rerank (k : Fin 3) (x : Ticket) (v : Vector11) (i : ℕ) (hi : i ≤ 44) :
    (Event.path k (rerank k x v)).site i = (Event.path k x).site i := by
  rw [← drawSite k _ i hi,← drawSite k x i hi,same_core]

theorem dir_rerank (k : Fin 3) (x : Ticket) (v : Vector11) (i : ℕ) (hi : i < 44) :
    (Event.path k (rerank k x v)).dir i = (Event.path k x).dir i := by
  change Event.turn (rerank k x v) i = Event.turn x i
  rw [← sameDir k _ i hi,← sameDir k x i hi,same_core]

theorem end_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.terminal k (rerank k x v) = Event.terminal k x := by
  rw [← sameEnd k (rerank k x v),← sameEnd k x,draw_rerank]

variable {q : ℕ}

theorem active_rerank (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (w : Pool (Option (Fin q)) Ranks) (i : ℕ) (hi : i ≤ 4) :
    active k (fun l => rerank k (a l) (w (some l))) (rerank k r (w none)) z i =
      active k a r z i := by
  ext l
  have mem (u : Bucket q) (x : Ticket) : l ∈ active k u x z i ↔
      (Event.path k (u l)).site (4*z.val+i) = (Event.path k x).site (4*z.val+i) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [mem,mem]
  rw [site_rerank _ _ _ _ (by omega),site_rerank _ r _ _ (by omega)]

theorem participants_rerank (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (w : Pool (Option (Fin q)) Ranks) :
    participants k (fun l => rerank k (a l) (w (some l))) (rerank k r (w none)) z =
      participants k a r z := by
  unfold participants carrier freshSet
  rw [active_rerank k a r z w 0 (by decide)]
  refine congrArg (_ ∪ ·) (biUnion_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [active_rerank k a r z w (i+1) (by omega),active_rerank k a r z w i (by omega)]

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def projected (k : Fin 3) (a : Bucket q) (r : Ticket)
    (w : Slice (Group (participants k a r)) Ranks) (z : Fin 11) :=
  Rank.allMiss (fun l : ↥(participants k a r z) => Rank.centered k z r (a l.val))
    (fun l => Rank.following k z r (a l.val)) (Rank.digitsAt z (w z none))
    (fun l => Rank.digitsAt z (w z (some l)))

theorem projected_eq (k : Fin 3) (a : Bucket q) (r : Ticket)
    (v : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    rawMask (unpaid k (fun l => rerank k (a l) (v (some l))) (rerank k r (v none))) z =
      projected k a r (select (label (participants k a r)) v) z := by
  have cen (x : Ticket) (d : Vector11) :
      Rank.centered k z (rerank k r (v none)) (rerank k x d) = Rank.centered k z r x := by
    funext i
    unfold Rank.centered
    rw [site_rerank _ _ _ _ (by omega),site_rerank _ _ _ _ (by omega)]
  have fol (x : Ticket) (d : Vector11) :
      Rank.following k z (rerank k r (v none)) (rerank k x d) = Rank.following k z r x := by
    funext i
    unfold Rank.following
    rw [dir_rerank _ _ _ _ (by omega),dir_rerank _ _ _ _ (by omega)]
  rw [Rank.ticket_mask]
  ext i
  rw [Rank.mem_all,projected,Rank.mem_all]
  simp only [Function.comp_apply,cen,fol,Rank.ticketDigits,rank_rerank,select,label,
    Option.map_none,Option.map_some]
  constructor
  · exact fun h l => h l.val
  · intro h l
    by_cases mem : l ∈ participants k a r z
    · exact h ⟨l,mem⟩
    · exact mem_filter.mpr ⟨mem_univ _,fun c =>
        (mem (contains (active k a r z) (show i.val ≤ 4 by omega)
          (mem_filter.mpr ⟨mem_univ _,c⟩))).elim⟩

end Refresh

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)

/-- With owners, directions and terminal columns fixed, integrate every
function of all eleven physical unpaid masks using just the rank words
of participants and one target per block. -/
theorem average_masks {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    (F : (Fin 11 → Miss) → ℚ) :
    (∑ v : Pool (Option (Fin q)) Ranks,
      F (rawMask (unpaid k (fun l => rerank k (a l) (v (some l))) (rerank k r (v none))))) *
      ((∏ z : Fin 11, Paths.radix z.val ^ (incoming (MiddleBand.physical k q) a r z +
        arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ w, F (projected k a r w) := by
  refine Eq.trans ?_ (rank_average k a r (fun w => F (projected k a r w)))
  refine congrArg (· * ((∏ z : Fin 11, Paths.radix z.val ^
    (incoming (MiddleBand.physical k q) a r z +
      arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ)) ?_
  exact sum_congr rfl fun v _ => congrArg F (funext (projected_eq k a r v))

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh

variable {X A B V : Type} {q : ℕ}

def replaceAll (put : X → V → X) (x : X × (Fin q → X)) (v : Option (Fin q) → V) :=
  (put x.1 (v none),fun l => put (x.2 l) (v (some l)))

def allValues (get : X → V) (x : X × (Fin q → X)) : Option (Fin q) → V
  | none => get x.1
  | some i => get (x.2 i)

theorem shuffle [Fintype X] [Fintype V] [Nonempty V]
    (put : X → V → X) (get : X → V)
    (back : ∀ x v, put (put x v) (get x) = x) (read : ∀ x v, get (put x v) = v)
    (F : X × (Fin q → X) → ℚ) :
    (∑ x, F x) = ∑ x, avg (fun v => F (replaceAll put x v)) := by
  let D := X × (Fin q → X)
  let R := Option (Fin q) → V
  let s : D × R → D × R := fun x => (replaceAll put x.1 x.2,allValues get x.1)
  have h : Function.Involutive s := by
    rintro ⟨⟨r,a⟩,v⟩
    apply Prod.ext
    · apply Prod.ext
      · exact back r (v none)
      · funext l
        exact back (a l) (v (some l))
    · funext i
      cases i with
      | none => exact read r (v none)
      | some l => exact read (a l) (v (some l))
  have eq := Equiv.sum_comp (⟨s,s,h,h⟩ : D × R ≃ D × R) (fun x => F x.1)
  simp only [Fintype.sum_prod_type,s,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum] at eq
  unfold avg
  rw [← sum_div]
  have pos : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (eq_div_iff pos).mpr (by rw [mul_comm]; exact eq.symm)

end Refresh

namespace Refresh
open Start InteriorFold.Bands.Boundary

variable {X A B V : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype V] [Nonempty V]
  {q : ℕ}

def keep (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ) (x : X × (Fin q → X)) : ℚ :=
  if occupiedBy e (t x.1) x.2 = S then F x.1 x.2 else 0

theorem fiber_sum (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ) :
    avg (fun r => fiber e (t r) S (F r)) =
      (∑ x, keep e t S F x) / (Fintype.card (Fin q → B) : ℚ) / (Fintype.card X : ℚ) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply congrArg (· / (Fintype.card X : ℚ))
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (peel e q).symm (fun a => keep e t S F (r,a)),
    Fintype.sum_prod_type,sum_div]
  unfold fiber avg
  dsimp only
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have h (y : Fin q → B) :
      occupiedBy e (t r) ((peel e q).symm (x,y)) = centerSet (t r) x := by
    simp [occupiedBy,peel]
  by_cases c : centerSet (t r) x = S <;> simp [c,keep,h]

theorem fiber_refresh (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ)
    (put : X → V → X) (get : X → V)
    (back : ∀ x v, put (put x v) (get x) = x) (read : ∀ x v, get (put x v) = v)
    (fixT : ∀ x v, t (put x v) = t x)
    (fixA : ∀ x v, (e (put x v)).1 = (e x).1) :
    avg (fun r => fiber e (t r) S (F r)) =
      avg (fun r => fiber e (t r) S fun a =>
        avg fun v : Option (Fin q) → V =>
          F (put r (v none)) (fun l => put (a l) (v (some l)))) := by
  rw [fiber_sum,fiber_sum,shuffle put get back read]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  have h (v : Option (Fin q) → V) :
      occupiedBy e (t (put x.1 (v none))) (fun l => put (x.2 l) (v (some l))) =
        occupiedBy e (t x.1) x.2 := by
    simp only [occupiedBy,fixT,fixA]
  by_cases c : occupiedBy e (t x.1) x.2 = S
  · simp only [keep,replaceAll,h,if_pos c]
  · simp [keep,replaceAll,h,c,avg]

end Refresh

namespace Refresh
open Contacts Paths Batch Start
open _root_.Alias29.Digest (Ticket)

theorem rerank_back (k : Fin 3) (x : Ticket) (v : Vector11) :
    rerank k (rerank k x v) (Paths.splitRanks x.2).1 = x := by
  apply (draw k).injective
  rw [draw_rerank,draw_rerank]
  rfl

theorem owner_fixed (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.owner k (rerank k x v) = Event.owner k x := by
  change (draw k (rerank k x v)).1.1 = (draw k x).1.1
  rw [same_core]

theorem fiber_ranks {q : ℕ} (k : Fin 3) (S : Finset (Fin q))
    (F : Ticket → Bucket q → ℚ) :
    avg (fun r => fiber (unpackTicket k) (Event.owner k r) S (F r)) =
      avg (fun r => fiber (unpackTicket k) (Event.owner k r) S fun a =>
        avg fun v : Pool (Option (Fin q)) Ranks =>
          F (rerank k r (v none)) (fun l => rerank k (a l) (v (some l)))) := by
  letI : Nonempty Vector11 := ⟨fun z => ⟨0,(Paths.limits z.val).1⟩⟩
  exact fiber_refresh (unpackTicket k) (Event.owner k) S F (rerank k)
    (fun x => (Paths.splitRanks x.2).1) (rerank_back k) (rank_rerank k)
    (owner_fixed k) (owner_fixed k)

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)

theorem rebuild (k : Fin 3) (x : Ticket) (v : Vector11) :
    rerank k x v = (x.1,Paths.splitRanks.symm (v,(Paths.splitRanks x.2).2)) := by
  apply (draw k).injective
  rw [draw_rerank]
  change ((draw k x).1,v,(draw k x).2.2) =
    sample k (x.1,Paths.splitRanks.symm (v,(Paths.splitRanks x.2).2))
  unfold sample
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

theorem path_fixed (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.path k (rerank k x v) = Event.path k x := by
  rw [rebuild]
  rfl

variable {q : ℕ}

def helpers (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) : Bucket q :=
  fun l => rerank k (a l) (v (some l))

theorem tapes_fixed (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) :
    Event.tapes k (helpers k a v) = Event.tapes k a := by
  have eq : helpers k a v = fun l =>
      ((a l).1,Paths.splitRanks.symm (v (some l),(Paths.splitRanks (a l).2).2)) :=
    funext fun _ => rebuild ..
  rw [eq]
  rfl

theorem terminal_fixed (k : Fin 3) (a : Bucket q) (v : Pool (Option (Fin q)) Ranks) :
    Event.terminal k ∘ helpers k a v = Event.terminal k ∘ a :=
  funext fun _ => end_rerank ..

theorem selected_fixed (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool)
    (a : Bucket q) (r : Ticket) (v : Pool (Option (Fin q)) Ranks) :
    selected P k j b (helpers k a v) (rerank k r (v none)) = selected P k j b a r := by
  unfold selected firstFrame
  rw [tapes_fixed,path_fixed]

end Refresh

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def offCenter (p : Tapes (Fin q)) (w : Path) (s : ℕ) :=
  ∃ l, p.pos l s ≠ w.site s ∧ ∃ b, step (p.pos l s) b = Sibling w s

def request (p : Tapes (Fin q)) (w : Path) (j s : ℕ) :=
  if s < j then offCenter p w s ∨ Immediate p w s
  else if s = j then True else
    offCenter p w s ∨ Joined p (45-s) (s+1) (Sibling w s)

theorem need {k : Fin 3} {a : Bucket q} {r : Ticket} {j s : ℕ}
    (hit : prefixOK k j a r) (hs : s < 44) (no : unpaid k a r s) :
    request (Event.tapes k a) (Event.path k r) j s := by
  unfold request
  split
  · next lt => exact prior_contact hit lt no
  split
  · trivial
  rcases hit.1.1 s hs with h|h
  · exact Or.inr h
  obtain ⟨l,e,rank⟩ := h
  exact Or.inl ⟨l,fun c => no ⟨l,c,Or.inr rank⟩,_,e⟩

def tests (k : Fin 3) (j : ℕ) (t : Timeline) (a : Bucket q) (r : Ticket)
    (M : Fin 11 → Miss) :=
  Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
    ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) ∧
      ∀ i ∈ M z, request (Event.tapes k a) (Event.path k r) j (4*z.val+i.val)

theorem required {k : Fin 3} {a : Bucket q} {r : Ticket} {j : ℕ}
    (hit : prefixOK k j a r) :
    tests k j (tapeRecord k a r j) a r (rawMask (unpaid k a r)) := by
  refine ⟨hit.1.2,fun z => ⟨physical_mask hit z,?_⟩⟩
  intro i hi
  exact need hit (by omega) (mem_filter.mp hi).2

theorem rerank_tests (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) (t : Timeline)
    (v : Pool (Option (Fin q)) Ranks)
    (hit : prefixOK k j (helpers k a v) (rerank k r (v none)))
    (recEq : tapeRecord k (helpers k a v) (rerank k r (v none)) j = t) :
    tests k j t a r (projected k a r (select (label (participants k a r)) v)) := by
  have h := required hit
  have masks : rawMask (unpaid k (helpers k a v) (rerank k r (v none))) =
      projected k a r (select (label (participants k a r)) v) :=
    funext (projected_eq k a r v)
  unfold tests at h ⊢
  rw [recEq,masks,terminal_fixed,end_rerank,tapes_fixed,path_fixed] at h
  exact h

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
