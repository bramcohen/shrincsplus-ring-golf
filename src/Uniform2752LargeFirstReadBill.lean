import Uniform2752LargeFirstReadNext
import Uniform2752LargeFirstReadExitCost
import Uniform2752LargeFirstReadDraws
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
include h

variable [Subsingleton N] {n : ℕ} (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (i : I) (hi : i ∈ D)

/-- A final ordinary tip may be read at 45, but never from a
label at the center at 44. -/
def centerStop (a : Visits t c P N) : Prop :=
  ∀ i ∈ D, (paths45 k (b.tape i) (b.pick a i)).site 44 = (Event.path k r).site 44 →
    (b.loc a).start ≤ 44

include sorted hi

theorem prior_gap (u a : Visits t c P N) (lt : e.symm u < e.symm a)
    (eq : b.pick u i = b.pick a i) (fresh : (b.loc a).continued = false) :
    (b.loc u).finish < (b.loc a).start := by
  have le := sorted lt.le
  simp only [e.apply_symm_apply] at le
  have ne : u ≠ a := fun h => lt.ne (congrArg e.symm h)
  rcases b.apart D h i hi u a ne eq with left|right
  · exact left.resolve_right (fun hz => Bool.noConfusion (fresh.symm.trans hz.2.1))
  exact ((preceding_priority (b.span D h a).1 right).not_ge le).elim

theorem replaced (u v a : Visits t c P N)
    (time : (b.loc u).finish = (b.loc v).start)
    (meet : b.pick u i = b.pick v i)
    (yes : (b.loc v).continued = true) (dur : (b.loc v).start < (b.loc v).finish)
    (last : latest b.pick e i u a) (fresh : (b.loc a).continued = false) : False := by
  have lt := b.prior_gap D h e sorted i hi u a last.1 last.2.1 fresh
  have earlier (x y : Visits t c P N) (less : priority (b.loc x) < priority (b.loc y)) :
      e.symm x < e.symm y := by
    by_contra! rev
    have le := sorted rev
    simp only [e.apply_symm_apply] at le
    exact less.not_ge le
  exact last.2.2 v
    (earlier u v (preceding_priority (b.span D h u).1 (Or.inr ⟨time,yes,dur⟩)))
    (earlier v a (earlier_priority (time.symm.trans_lt lt))) (meet.symm.trans last.2.1)

theorem latest_exit (u : Runs t c) (a : Visits t c P N)
    (last : latest b.pick e i (.inr (.inl u)) a)
    (fresh : (b.loc a).continued = false) (stop : b.centerStop D a) :
    b.out (.inr (.inl u)) := by
  by_contra stay
  have lt := b.prior_gap D h e sorted i hi _ _ last.1 last.2.1 fresh
  have early : (p.runPoint k t r c x u).finish < 44 := by
    by_contra! late
    have time := le_antisymm (p.run_stop k t r c x u) late
    have hit := (p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback
      (b.tape i) (h.active i hi) u).2.1.trans (not_ne_iff.mp stay)
    rw [time] at hit
    apply (lt.trans_le (stop i hi ?_)).not_ge late
    rw [← last.2.1]
    exact Fin.ext hit
  obtain ⟨j,eq,time⟩ := p.next_entry k t r S c (b.labels i) x (b.naming i) b.fallback
    (b.tape i) (h.active i hi) u stay early
  exact b.replaced D h e sorted i hi (.inr (.inl u)) (.inr (.inl (.inl j))) a time.symm eq.symm rfl
    (p.run_times k t r c x (.inl j)).2.1 last fresh

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (a : Visits t c P N) (g : Bool)

/-- A declined near arrival can pay at lag ten, and also at lag nine
for a guard. This is separate from the ordinary block exit count. -/
def immediate (s d : ℕ) (guard : Bool) : ℚ :=
  if s = d+11 then 1 else if guard = true ∧ s = d+10 then 3 else 0

theorem immediate_nn (s d : ℕ) (guard : Bool) : 0 ≤ immediate s d guard := by
  unfold immediate
  split_ifs <;> norm_num

def declineCost : Visits t c P N → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (fun n => immediate (b.loc a).start (b.date n) g))

theorem declineCost_nn (z : Visits t c P N) : 0 ≤ b.declineCost a g z := by
  rcases z with u|u|n
  · exact le_rfl
  · exact le_rfl
  exact immediate_nn _ _ _

theorem declineCost_sum [Fintype P] [Fintype N] :
    ∑ z, b.declineCost a g z = ∑ n, immediate (b.loc a).start (b.date n) g := by
  simp only [Visits,Fintype.sum_sum_type,declineCost,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]

theorem immediate_pay [Fintype P] [Fintype N] (dest : target (Event.path k r) (b.loc a) g)
    (n : N) (lt : (b.loc (.inr (.inr n))).finish < (b.loc a).start) :
    increment (b.loc (.inr (.inr n))) (b.loc a) ≤ b.declineCost a g (.inr (.inr n)) := by
  by_cases zero : increment (b.loc (.inr (.inr n))) (b.loc a) = 0
  · rw [zero]
    exact b.declineCost_nn _ _ _
  have active := b.decline_pay a g dest n lt zero
  change Retained.Local.delta _ ((b.loc a).start-(b.date n+1)) _ ≤
    immediate (b.loc a).start (b.date n) g
  unfold Retained.Local.delta
  split
  · rcases active with time|⟨guard,time⟩
    · rw [show (b.loc a).start-(b.date n+1) = 10 by omega,immediate,if_pos time]
      norm_num
    rw [show (b.loc a).start-(b.date n+1) = 9 by omega,immediate,if_neg (by omega),
      if_pos ⟨guard,time⟩]
    norm_num
  exact immediate_nn _ _ _

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] (a : Visits t c P N) (g : Bool)

def credit (y : Visits t c P N) :=
  exitCost b.loc b.out a g y + b.declineCost a g y

theorem credit_nn (y : Visits t c P N) : 0 ≤ b.credit a g y :=
  add_nonneg (exitCost_nn _ _ _ _ _) (b.declineCost_nn _ _ _)

def surcharge (m : ℕ) : ℚ :=
  (Retained.Local.exitPrice (Event.width k) m (b.loc a).start g : ℚ) +
    ∑ n, immediate (b.loc a).start (b.date n) g

include h in
theorem credit_le (i : I) (hi : i ∈ D) (m : ℕ) (adm : FirstCover.admissible k q m t)
    (hg : g = true → (b.loc a).start = 44) :
    ∑ y, b.credit a g y ≤ b.surcharge a g m := by
  unfold credit surcharge
  rw [sum_add_distrib,b.declineCost_sum]
  exact add_le_add (b.out_price D h a g i hi m adm hg) le_rfl

variable [Subsingleton N] {n : ℕ} (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))

include h sorted in
theorem cover_pair (edge : Visits t c P N → Visits t c P N → ℚ)
    (nn : ∀ y, 0 ≤ edge y a)
    (stop : b.centerStop D a) (fresh : (b.loc a).continued = false)
    (dest : target (Event.path k r) (b.loc a) g)
    (points : ∀ i ∈ D, ∀ z, latest b.pick e i (.inl z) a →
      (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤ edge (.inl z) a)
    (i : I) (hi : i ∈ D) (y : Visits t c P N) (last : latest b.pick e i y a) :
    increment (b.loc y) (b.loc a) ≤ b.credit a g y + edge y a * Retained.Prefix.scale (b.loc a) := by
  have lt := b.prior_gap D h e sorted i hi y a last.1 last.2.1 fresh
  rcases y with z|u|n
  · rw [leg_rate _ _ lt]
    exact le_add_of_nonneg_of_le (b.credit_nn _ _ _) (mul_le_mul_of_nonneg_right
      (points i hi z last) (Retained.Prefix.scale_pos _).le)
  · have out := b.latest_exit D h e sorted i hi u a last fresh stop
    exact le_add_of_le_of_nonneg ((b.out_pay D h a g i hi dest _ out lt).trans
      (le_add_of_nonneg_right (b.declineCost_nn _ _ _)))
      (mul_nonneg (nn _) (Retained.Prefix.scale_pos _).le)
  exact le_add_of_le_of_nonneg ((b.immediate_pay a g dest n lt).trans
    (le_add_of_nonneg_left (exitCost_nn _ _ _ _ _))) (mul_nonneg (nn _) (Retained.Prefix.scale_pos _).le)

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [Subsingleton N] {n : ℕ}
    (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (m : ℕ) (base : Visits t c P N → ℚ) (edge : Visits t c P N → Visits t c P N → ℚ)

def priceAt (a : Visits t c P N) (g : Bool) (d : ℕ) :=
  (Retained.Local.basicPrice (Event.width k) q (b.loc a).start - d + b.surcharge a g m) /
    Retained.Prefix.scale (b.loc a)

structure Paid : Prop where
  forced : ∀ a, (b.loc a).continued = true →
    1 / 2^((b.loc a).finish-(b.loc a).start) ≤ base a
  point : ∀ a, (b.loc a).continued = false →
    b.centerStop D a ∧ ∃ g : Bool, (g = true → (b.loc a).start = 44) ∧
    target (Event.path k r) (b.loc a) g ∧ ∃ R,
      Deduction b.pick e D a R ∧ b.priceAt m a g R.card ≤ base a
  donor : ∀ a, (b.loc a).continued = false → ∀ i ∈ D, ∀ z, latest b.pick e i (.inl z) a →
    (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤ edge (.inl z) a

include h sorted in
theorem rates (adm : FirstCover.admissible k q m t) (live : D.Nonempty)
    (nn : ∀ z w, 0 ≤ edge z w) (paid : b.Paid D e m base edge) :
    Retained.Prefix.Rates b.loc b.pick base (fun d a => edge a d) e D (Event.width k) := by
  apply rates_of_deductions b.loc b.pick base edge e D _ paid.forced
  intro a fresh
  obtain ⟨i,hi⟩ := live
  obtain ⟨stop,g,hg,dest,R,ded,bound⟩ := paid.point a fresh
  have small : (b.loc a).src < 2049 := by
    rw [← (b.witness D h i hi a).1]
    exact Fin.isLt _
  refine ⟨small,R,b.credit a g,ded,b.credit_nn _ _,?_,?_⟩
  · exact b.cover_pair D h a g e sorted edge (fun y => nn y a) stop fresh dest (paid.donor a fresh)
  exact le_trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (b.credit_le D h a g i hi m adm hg)) (Retained.Prefix.scale_pos _).le) bound

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (A : Finset P)

def arc (u a : Visits t c P N) : ℚ :=
  if (b.loc a).continued then 0 else
    (leg (b.loc u) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start)

theorem arc_nn (u a : Visits t c P N) : 0 ≤ b.arc u a := by
  unfold arc
  split
  · exact le_rfl
  exact div_nonneg (Donor.Leg.nonneg _) (by positivity)

def allowed (u a : Visits t c P N) := (b.loc a).continued = false ∧
  (leg (b.loc u) (b.loc a)).delta ≠ 0

def donor [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) : ℚ :=
  if u ∈ A.image Sum.inl then b.arc u a else 0

theorem donor_nn [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) : 0 ≤ b.donor A u a := by
  unfold donor
  split
  · exact b.arc_nn _ _
  exact le_rfl

theorem allowed_of_ne [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) (ne : b.donor A u a ≠ 0) :
    u ∈ A.image Sum.inl ∧ b.allowed u a := by
  unfold donor at ne
  split at ne
  next mem =>
    refine ⟨mem,?_⟩
    unfold arc at ne
    split at ne
    · exact (ne rfl).elim
    next h => exact ⟨Bool.eq_false_iff.mpr h,fun zero => ne (by rw [zero,zero_div])⟩
  exact (ne rfl).elim

/-- A point excluded from the source pool is either terminal or
immediately overwritten by a run on the same label. -/
def closed (z : P) (i : I) :=
  (∀ a, (b.loc a).continued = false → b.obs z i = b.pick a i →
    (b.loc a).start ≤ (b.point z).finish) ∨
  ∃ y, (b.point z).finish = (b.loc y).start ∧ b.obs z i = b.pick y i ∧
    (b.loc y).continued = true ∧ (b.loc y).start < (b.loc y).finish

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
include h

variable [DecidableEq P] [DecidableEq N] [Subsingleton N] {n : ℕ}
  (e : Fin n ≃ Visits t c P N) (sorted : Monotone (fun z => priority (b.loc (e z))))
  (A : Finset P) (off : ∀ z ∉ A, ∀ i ∈ D, b.closed z i)

include sorted off in
theorem allowed_point (a : Visits t c P N)
    (fresh : (b.loc a).continued = false) (i : I) (hi : i ∈ D)
    (z : P) (last : latest b.pick e i (.inl z) a) :
    (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤
      b.donor A (.inl z) a := by
  have mem : z ∈ A := by
    by_contra miss
    rcases off z miss i hi with terminal|⟨v,time,same,yes,dur⟩
    · have gap := b.prior_gap D h e sorted i hi (.inl z) a last.1 last.2.1 fresh
      exact gap.not_ge (terminal a fresh last.2.1)
    exact b.replaced D h e sorted i hi (.inl z) v a time same yes dur last fresh
  rw [donor,if_pos (mem_image_of_mem _ mem),arc,if_neg (by simp [fresh])]
  exact le_rfl

omit h in
theorem closed_fixed (z : P) (i : I) (a : Fixed c)
    (same : b.obs z i = fixedLabel c (b.labels i) b.fallback a)
    (time : (b.point z).finish = (p.fixedPoint k t r c x a).start) : b.closed z i :=
  Or.inr ⟨.inr (.inl (.inr (.inr a))),time,same,rfl,(p.run_times k t r c x (.inr (.inr a))).2.1⟩

omit h in
theorem closed_decline (z : P) (i : I) (a : N)
    (same : b.obs z i = b.near a i)
    (time : (b.point z).finish = b.date a) : b.closed z i :=
  Or.inr ⟨.inr (.inr a),time,same,rfl,Nat.lt_succ_self _⟩

omit h in
theorem closed_guard (z : P) (i : I) (date : (b.point z).finish = 44)
    (stop : ∀ y, b.obs z i = b.obs y i → (b.point y).start ≤ 44) :
    b.closed z i := by
  left
  intro a fresh same
  rw [date]
  rcases a with y | u | n
  · exact stop y same
  · exact (p.run_times k t r c x u).2.1.le.trans (p.run_stop k t r c x u)
  exact Bool.noConfusion (show true = false from fresh)

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)

/-- M is the first-marker group. A contains the points still available
to serve as matching sources after their own observation. -/
structure Layout : Prop where
  stop : ∀ z, b.centerStop D (.inl z)
  endAt : ∀ z, guard z = true → (b.point z).start = 44
  frame : ∀ z, target (Event.path k r) (b.point z) (guard z)
  first : ∀ i ∈ D, Set.InjOn (fun z => b.obs z i) ↑M
  closed : ∀ z ∉ A, ∀ i ∈ D, b.closed z i

def reserved (z : P) : Finset (Visits t c P N) :=
  if z ∈ M then beforeSet (number e) (M.image Sum.inl) (.inl z) else ∅

def rateAt (a : Visits t c P N) : ℚ :=
  if (b.loc a).continued then 1 / 2^((b.loc a).finish-(b.loc a).start)
  else max 0 (match a with
    | .inl z => b.priceAt m a (guard z) (reserved e M z).card
    | .inr (.inl (.inr (.inl u))) => b.priceAt m a false (excluded e u)
    | _ => 0)

theorem rate_nn (a : Visits t c P N) : 0 ≤ b.rateAt e m M guard a := by
  unfold rateAt
  split
  · positivity
  exact le_max_left _ _

theorem reserve_ok (layout : b.Layout D M A guard) (z : P) :
    Deduction b.pick e D (.inl z) (reserved e M z) := by
  unfold reserved
  split
  next yes =>
    apply group_rank _ _ _ _ _ (mem_image_of_mem _ yes)
    intro i hi a ha u hu eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    rw [layout.first i hi hx hy eq]
  exact deduction_none _ _ _ _

theorem extra_frame (a : Extras t c) :
    target (Event.path k r) (p.extraPoint k t r c x a) false := by
  let s := (p.extraPoint k t r c x a).start
  change Donor.normalTarget (Event.path k r) s (Rank.arrivalSite (Event.path k r) s)
  refine ⟨s,0,⟨((Event.path k r).dir s).toNat,?_,?_⟩,rfl,by decide⟩
  · cases (Event.path k r).dir s <;> decide
  simp [Rank.arrivalSite]

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)

variable (layout : b.Layout D M A guard) (sorted : Monotone (fun z => priority (b.loc (e z))))

include layout h in
theorem stop_fresh (a : Visits t c P N) (no : (b.loc a).continued = false) :
    b.centerStop D a := by
  rcases a with z|u|n
  · exact layout.stop z
  · intro _ _ _
    exact (p.run_times k t r c x u).2.1.le.trans (p.run_stop k t r c x u)
  exact Bool.noConfusion (show true = false from no)

include layout sorted h in
theorem paid : b.Paid D e m (b.rateAt e m M guard) (b.donor A) := by
  constructor
  · intro a yes
    unfold rateAt
    rw [if_pos yes]
  · intro a no
    refine ⟨b.stop_fresh D h M A guard layout a no,?_⟩
    unfold rateAt
    rw [if_neg (by simp [no])]
    rcases a with z|u|n
    · exact ⟨guard z,layout.endAt z,layout.frame z,_,b.reserve_ok D e M A guard layout z,
        le_max_right _ _⟩
    · rcases u with u|u|u
      · exact Bool.noConfusion (show true = false from no)
      · rcases u with ⟨z,u⟩
        exact ⟨false,fun bad => Bool.noConfusion bad,extra_frame ⟨z,u⟩
          (p := p) (k := k) (t := t) (r := r) (x := x) (c := c),
          _,b.block_deduction D h e z u,le_max_right _ _⟩
      exact Bool.noConfusion (show true = false from no)
    exact Bool.noConfusion (show true = false from no)
  intro a no i hi z last
  exact b.allowed_point D h e sorted A layout.closed a
    no i hi z last

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)


def bill : ℚ :=
  Donor.direct b.allowed (b.rateAt e m M guard) (b.donor A) (A.image Sum.inl) univ

theorem bill_nn : 0 ≤ b.bill e m M A guard :=
  sum_nonneg fun _ _ => Donor.charge_nonneg (b.rate_nn e m M guard) (b.donor_nn A) _ _

theorem count [Fintype I] (hq : 0 < q) (adm : FirstCover.admissible k q m t)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (properties : D.Nonempty → b.Valid D ∧ b.Layout D M A guard)
    (same : ∀ i ∈ D, ∀ z, (b.tape i z).1 = Event.owner k r ↔ z ∈ S)
    (recover : ∀ i ∈ D, ∀ j ∈ D, b.tape i = b.tape j →
      (∀ a, b.pick a i = b.pick a j) → i = j) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card * b.bill e m M A guard := by
  rcases D.eq_empty_or_nonempty with zero|live
  · rw [zero,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by unfold Retained.Prefix.share;positivity) (b.bill_nn _ _ _ _ _)
  obtain ⟨valid,layout⟩ := properties live
  have hw : Event.width k ≤ 2049 := (Event.limits k).2.trans (by decide)
  have width : 2 ≤ Event.width k := by fin_cases k <;> decide
  have paid := b.paid D valid e m M A guard layout sorted
  exact b.direct_count D valid (Event.owner k r) (b.rateAt e m M guard) (b.donor A)
    (b.rate_nn e m M guard) (b.donor_nn A) hw width hq rfl same recover
    (A.image Sum.inl) b.allowed (b.allowed_of_ne A) e sorted
    (b.rates D valid e sorted m _ _ adm live (b.donor_nn A) paid)

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
