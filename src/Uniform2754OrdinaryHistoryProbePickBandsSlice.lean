import Uniform2754OrdinaryHistoryProbePickBandsWell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def live (g : H → Status) := univ.filter (fun j => (g j).live=true)
def entered (g : H → Status) (r : H → Run) :=
  univ.filter fun j => (g j).live=false ∧ r j ≠ .dark
def released (w : ℕ) (g : H → Status) :=
  univ.filter fun j => ∃ i a m,g j = .released w i a m
def moved (b : ℕ) (g : H → Status) (r : H → Run) :=
  afterwards b g defer (Choice.plain ∘ r)

theorem activeLive (mem : r ∈ Wide.available u b g) {j : H} (h : j ∈ live g) :
    r j ≠ .dark := by
  have hr := List.mem_toFinset.mp (Fintype.mem_piFinset.mp mem j)
  rw [Paired.menu,if_pos (mem_filter.mp h).2] at hr
  intro dark
  rw [dark] at hr
  exact (by decide +kernel : Run.dark ∉ rootRuns) hr

theorem movedOff (j : H) (off : r j = .dark) :
    moved b g r j = g j := by
  simp only [moved,afterwards,Status.after,Function.comp_apply,Choice.shape,off,if_true]

theorem origin (old : Well b g) (j : H) :
    j ∉ released b g := by
  intro p
  obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
  have h := old.ready j
  rw [e] at h
  exact (Nat.lt_irrefl b) h.1

theorem retained (w : ℕ) (earlier : w < b) :
    released w (moved b g r) = released w g \ entered g r := by
  ext j
  by_cases h : r j = .dark
  · simp [released,entered,h,movedOff (b:=b) (g:=g) j h]
  have off : j ∉ released w (moved b g r) := by
    intro p
    obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
    unfold moved afterwards Status.after at e
    split_ifs at e
    all_goals first | contradiction | exact h ‹_› | exact (Nat.ne_of_gt earlier) (Status.released.inj e).1
  simp only [off,mem_sdiff,false_iff,not_and,not_not]
  intro p
  obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
  exact mem_filter.mpr ⟨mem_univ _,by rw [e];rfl,h⟩

#print axioms retained
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem allActive (h : Well b g) (mem : r ∈ Wide.available u b g) :
    live (moved b g r) ∪ released b (moved b g r) = live g ∪ entered g r := by
  ext j
  by_cases off : r j = .dark
  · have notOld : j ∉ live g := fun a => activeLive mem a off
    have keptLive : j ∉ live (moved b g r) := by
      simpa only [live,mem_filter,movedOff (b:=b) (g:=g) j off] using notOld
    have born : j ∉ released b (moved b g r) := by
      simpa only [released,mem_filter,movedOff (b:=b) (g:=g) j off] using origin h j
    simp [keptLive,born,notOld,entered,off]
  have active : j ∈ live g ∪ entered g r := by
    cases e : (g j).live <;> simp [live,entered,e,off]
  rw [iff_true_intro active,iff_true,mem_union]
  simp only [live,released,mem_filter,mem_univ,true_and]
  unfold moved afterwards Status.after
  split_ifs
  · exact (off ‹_›).elim
  · exact .inl rfl
  exact .inr ⟨_,_,_,rfl⟩

theorem separate (g : H → Status) (w : ℕ) :
    Disjoint (live g) (released w g) := by
  refine disjoint_left.mpr fun j a z => ?_
  obtain ⟨i,k,m,e⟩ := (mem_filter.mp z).2
  have p := (mem_filter.mp a).2
  rw [e] at p
  contradiction

theorem latest (h : Well b g) (mem : r ∈ Wide.available u b g) :
    (released b (moved b g r)).card =
      (live g).card + activations g r - (live (moved b g r)).card := by
  have sep : Disjoint (live g) (entered g r) := by
    refine disjoint_left.mpr fun j a z => ?_
    have p := (mem_filter.mp a).2
    rw [(mem_filter.mp z).2.1] at p
    contradiction
  have len := congrArg Finset.card (allActive h mem)
  rw [card_union_of_disjoint (separate ..),card_union_of_disjoint sep] at len
  change _ = (live g).card + (entered g r).card - _
  omega

#print axioms latest
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem fail (j : H) (on : r j ≠ .dark)
    (dead : (g j).rate u b (r j).first = 0) (ix : Fin 11) (e : ix.val=b) (m : Mask) :
    transition g u ix m r = 0 := by
  subst b
  rw [transition,←sends]
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ j) ?_) _
  simp only [Paired.cost,Choice.shape,if_neg on,dead,zero_mul,zero_div]

theorem lastRetained (old : Well b g) (ix : Fin 11) (e : ix.val=b) (m : Mask)
    (ok : transition g u ix m r ≠ 0) (w : ℕ) (age : w+1=b) :
    released w (moved b g r) = released w g := by
  rw [retained w (by omega)]
  refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun j z s => ?_)
  obtain ⟨i,a,v,h⟩ := (mem_filter.mp z).2
  exact ok (fail j (mem_filter.mp s).2.2
    (by rw [h];exact Assignment.nextDark (by omega)) ix e m)

theorem restricted (old : Well b g) (ix : Fin 11) (e : ix.val=b) (m : Mask)
    (ok : transition g u ix m r ≠ 0) (w : ℕ) (age : w+2=b)
    (j : H) (born : j ∈ released w g) (joins : j ∈ entered g r) :
    2 ≤ (r j).first := by
  by_contra! early
  obtain ⟨i,a,v,h⟩ := (mem_filter.mp born).2
  exact ok (fail j (mem_filter.mp joins).2.2
    (Assignment.twoLate old.plain h (by omega) early) ix e m)

#print axioms restricted
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def layer (b age : ℕ) (g : H → Status) :=
  if age ≤ b then released (b-age) g else ∅

structure Counts where
  lit : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq

def state (b : ℕ) (g : H → Status) : Counts :=
  ⟨(live g).card,(layer b 1 g).card,(layer b 2 g).card,(layer b 3 g).card⟩

def late (b : ℕ) (g : H → Status) (r : H → Run) :=
  (entered g r ∩ layer b 2 g).card

def Counts.advance (s : Counts) (j total t : ℕ) : Counts :=
  ⟨j,s.lit+total-j,s.one,s.two-t⟩

theorem updated (valid : Well b g) (mem : r ∈ Wide.available u b g)
    (ix : Fin 11) (e : ix.val=b) (m : Mask) (ok : transition g u ix m r ≠ 0) :
    state (b+1) (moved b g r) =
      (state b g).advance (live (moved b g r)).card (activations g r) (late b g r) := by
  have first : layer (b+1) 1 (moved b g r) = released b (moved b g r) := by
    simp [layer]
  have second : layer (b+1) 2 (moved b g r) = layer b 1 g := by
    by_cases h : 1 ≤ b
    · rw [layer,layer,if_pos (by omega),if_pos h,show b+1-2=b-1 by omega]
      exact lastRetained valid ix e m ok _ (by omega)
    rw [layer,layer,if_neg (by omega),if_neg h]
  have third : layer (b+1) 3 (moved b g r) = layer b 2 g \ entered g r := by
    by_cases h : 2 ≤ b
    · rw [layer,layer,if_pos (by omega),if_pos h,show b+1-3=b-2 by omega]
      exact retained _ (by omega)
    rw [layer,layer,if_neg (by omega),if_neg h,empty_sdiff]
  simp only [state,Counts.advance,late,first,second,third,latest valid mem,card_sdiff]

#print axioms updated
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


abbrev Weight := ℕ → ℕ → Counts → ℚ

def roll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (value : ℕ → ℕ → ℕ → ℚ) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then
      value (live (moved b.val g r)).card (activations g r) (late b.val g r)
    else 0)

theorem follows (b : Fin 11) (valid : Well b.val g) (u k : ℕ) (m : Mask)
    (value : Counts → ℕ → ℚ) :
    priced g u k b m (fun y => value (state (b.val+1) (afterwards b.val g defer y))
      (Paired.History2754Arrival.count g y)) =
      roll g u k b m (fun j n t => value ((state b.val g).advance j n t) n) := by
  unfold priced roll
  refine sum_congr rfl fun r hr => ?_
  by_cases ok : transition g u b m r=0
  · rw [ok,zero_mul,zero_mul]
  have eq := updated valid hr b rfl m ok
  simp only [moved] at eq ⊢
  rw [eq]

theorem stable (K : Finset H) :
    state 0 (Paired.rootGroup K) = ⟨K.card,0,0,0⟩ := by
  have eq : live (Paired.rootGroup K) = K := by
    ext j
    simp only [live,mem_filter,mem_univ,true_and]
    by_cases h : j ∈ K <;> simp [Paired.rootGroup,h,Status.live]
  simp [state,layer,eq]

#print axioms follows
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


structure Certificate (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (q : ℕ → ℚ) where
  value : Weight
  empty : 0 ≤ q 0
  init : ∀ n, 0 < n → n ≤ Fintype.card H → value 0 0 ⟨n,0,0,0⟩ ≤ q n
  finish : ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ value 7 a (state 7 g)
  step : ∀ b : Fin 11,b.val < 7 → ∀ a (g : H → Status),Well b.val g →
    roll g u k b ∅ (fun l n t => value (b.val+1) (max a n) ((state b.val g).advance l n t)) ≤
      value b.val a (state b.val g)

theorem rootClaim {d : Fin 4} {C : RowCost H} {j : Band} {q : ℕ → ℚ}
    (p : Certificate u k d C j q) : RootClaim u k d C j q := by
  refine ⟨fun b a g => p.value b a (state b g),⟨p.finish,?_⟩,p.empty,?_⟩
  · intro b hb a g valid
    have e := follows b valid u k ∅ (fun s n => p.value (b.val+1) (max a n) s)
    exact e.trans_le (p.step b hb a g valid)
  intro K h
  dsimp only
  rw [stable]
  exact p.init _ (card_pos.mpr h) (card_le_univ K)

#print axioms rootClaim
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def unitFee (v : Status) (r : Run) : ℚ :=
  if r=.dark then 1 else
  (if v.live then 1 else (1:ℚ)/4096) * (r.atom 1).copies / 16

def inflation (u b : ℕ) (v : Status) (r : Run) : ℚ :=
  if v.live=false ∧ r≠.dark then 4096 * v.rate u b r.first else 1

theorem feeSplit (u b : ℕ) (v : Status) (r : Run) :
    Wide.fee u b v r = inflation u b v r * unitFee v r := by
  simp only [Wide.fee,Paired.cost,Choice.shape,prepaid,if_true,Nat.cast_one,mul_one,
    inflation,unitFee]
  by_cases off : r=.dark
  · simp [off]
  cases v <;> simp only [Status.live,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,ne_eq,off,
    not_false_eq_true,and_true,Status.rate] <;> ring

def ticket (u b : ℕ) (g : H → Status) (r : H → Run) :=
  ∏ j ∈ entered g r,4096 * (g j).rate u b (r j).first

def tariff (g : H → Status) (r : H → Run) (n : ℚ) :=
  ∏ j,unitFee (g j) (r j) * (if (r j).wide then n else 1)

theorem splitPayment (u b : ℕ) (g : H → Status) (r : H → Run) (n : ℚ) :
    paidSend g u b r n = ticket u b g r * tariff g r n := by
  unfold paidSend ticket entered tariff
  rw [prod_filter,←prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [feeSplit,mul_assoc];rfl

def unitTransition (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :=
  ((tariff g r 0 + tariff g r 2)/2) * History2754.coeff b (Choice.plain ∘ r) m

theorem splitTransition (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    transition g u b m r = ticket u b.val g r * unitTransition g b m r := by
  rw [transition,unitTransition,splitPayment,splitPayment]
  ring

#print axioms splitTransition
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def high (b : ℕ) : Status → ℕ
  | .released w _ _ _ => if b-w=2 then 2 else 0
  | _ => 0

theorem top (h : Well b g) (j : H) (i u : ℕ) :
    (g j).rate u b i ≤ (g j).rate u b (high b (g j)) := by
  have valid := h.ready j
  cases e : g j with
  | centered | pending => exact le_rfl
  | released a t r m =>
    rw [e] at valid
    have rad : 0 < r := by rcases valid.2.2.1 with p|p|p <;> omega
    have hi : 1 ≤ premium r m := by unfold premium;split <;> omega
    simp only [Status.rate,high]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold enter
    split_ifs <;> omega

def charge (g : H → Status) (u b : ℕ) (S : Finset H) :=
  ∏ j ∈ S,4096 * (g j).rate u b (high b (g j))

theorem topTicket (h : Well b g) (u : ℕ) (r : H → Run) :
    ticket u b g r ≤ charge g u b (entered g r) := by
  exact prod_le_prod (fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..))
    (fun j _ => mul_le_mul_of_nonneg_left (top h j _ _) (by norm_num))

theorem unitNonneg (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ unitTransition g b m r := by
  have pos (n : ℚ) (hn : 0 ≤ n) : 0 ≤ tariff g r n := by
    refine prod_nonneg fun i _ => mul_nonneg ?_ ?_
    · unfold unitFee
      split_ifs <;> positivity
    split <;> first | exact hn | norm_num
  rw [unitTransition,←rankOnce]
  exact mul_nonneg (div_nonneg (add_nonneg (pos 0 le_rfl) (pos 2 (by norm_num))) (by norm_num))
    (div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity))

#print axioms topTicket
#print axioms unitNonneg
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def allowed (g : H → Status) (b : ℕ) (r : H → Run) :=
  ∀ j ∈ entered g r, j ∉ layer b 1 g ∧ (j ∈ layer b 2 g → 2 ≤ (r j).first)

theorem validRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : transition g u b m r ≠ 0) : allowed g b.val r := by
  intro j hj
  constructor
  · intro one
    unfold layer at one
    split at one
    · have p := lastRetained h b rfl m ok (b.val-1) (by omega)
      rw [retained _ (by omega)] at p
      have z : j ∈ released (b.val-1) g \ entered g r := by rw [p];exact one
      exact (mem_sdiff.mp z).2 hj
    exact notMem_empty _ one
  intro two
  unfold layer at two
  split at two
  · exact restricted h b rfl m ok (b.val-2) (by omega) j two hj
  exact (notMem_empty _ two).elim

def whenPaid (g : H → Status) (_u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  if allowed g b.val r then unitTransition g b m r else 0

theorem upper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    transition g u b m r ≤ charge g u b.val (entered g r) * whenPaid g u b m r := by
  unfold whenPaid
  split
  · rw [splitTransition]
    exact mul_le_mul_of_nonneg_right (topTicket h u r) (unitNonneg ..)
  rename_i off
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun p => off (validRow b h m p))

def slice (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H)
    (V : ℕ → ℚ) :=
  ∑ r ∈ (Wide.available u b.val g).filter (fun r => entered g r = S),
    whenPaid g u b m r * V (live (moved b.val g r)).card

theorem splitRoll (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t) :
    roll g u k b m V ≤
      ∑ S : Finset H,charge g u b.val S * (if S.card < k then
        slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold roll
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun S _ => ?_
  by_cases small : S.card < k
  · rw [if_pos small,slice,mul_sum]
    refine sum_le_sum fun r hr => ?_
    have e : entered g r=S := (mem_filter.mp hr).2
    have a : activations g r=S.card := congrArg Finset.card e
    rw [a,if_pos small,late,e,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
  rw [if_neg small,mul_zero]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
  rw [a,if_neg small,mul_zero]

#print axioms splitRoll
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def scan (n : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), p i * f i

def major (g : H → Status) (u b : ℕ) (S : Finset H) (p : ℕ → ℚ) :=
  ∀ d, (∑ x ∈ powersetCard d S,charge g u b x) ≤ p d

theorem scanBound {S : Finset H} {p f : ℕ → ℚ} (h : major g u b S p)
    (pos : ∀ n,0 ≤ f n) :
    (∑ x ∈ S.powerset,charge g u b x * f x.card) ≤ scan S.card p f := by
  have mem : ∀ x ∈ S.powerset,x.card ∈ range (S.card+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hx)))
  unfold scan
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun i _ => ?_
  have e : S.powerset.filter (fun x => x.card=i)=powersetCard i S := by
    ext x
    rw [mem_filter,mem_powersetCard,mem_powerset]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (pos i))
  rw [sum_mul]
  exact sum_le_sum fun x hx => le_of_eq (by rw [(mem_powersetCard.mp hx).2])

theorem majorLive (hu : Width u) (h : Well b g) (a : ℕ) :
    major g u b (layer b a g) (Assignment.agePrice (layer b a g).card) := by
  intro d
  refine Assignment.cohort (b:=b) hu h.plain h.marks _ (b-a) ?_ (fun j => high b (g j)) d
  intro j hj
  unfold layer at hj
  split at hj
  · exact (mem_filter.mp hj).2
  exact (notMem_empty _ hj).elim

def old (g : H → Status) (b : ℕ) :=
  univ \ (live g ∪ layer b 1 g ∪ layer b 2 g ∪ layer b 3 g)

def unit (n : ℕ) (rate : ℚ) (d : ℕ) := (n.choose d:ℚ) * rate^d

theorem oldMajor (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) :
    major g u b (old g b) (unit (old g b).card rate) := by
  have bound (j : H) (hj : j ∈ old g b) :
      4096 * (g j).rate u b (high b (g j)) ≤ rate := by
    have valid := h.ready j
    have off := (mem_sdiff.mp hj).2
    cases e : g j with
    | pending => exact pend
    | centered =>
      exact (off (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,by rw [e];rfl⟩))))).elim
    | released w t v k =>
      rw [e] at valid
      have lt : w < b := valid.1
      have mem (a : ℕ) (ha : w+a=b) : j ∈ layer b a g := by
        rw [layer,if_pos (by omega),show b-a=w by omega]
        exact mem_filter.mpr ⟨mem_univ _,t,v,k,e⟩
      have age : 4 ≤ b-w := by
        have o : w+1≠b := fun z => off (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem 1 z))))
        have p : w+2≠b := fun z => off (mem_union_left _ (mem_union_right _ (mem 2 z)))
        have q : w+3≠b := fun z => off (mem_union_right _ (mem 3 z))
        omega
      rw [Assignment.unitOld age]
      exact le_trans (by norm_num) on
  intro d
  calc
    _ ≤ ∑ _x ∈ powersetCard d (old g b),rate^d := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
      have m := prod_le_prod (s:=x) (fun j _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 4096)
        ((g j).ratePos u b (high b (g j)))) (fun j hj => bound j (sub hj))
      rw [prod_const,card] at m
      exact m
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,unit]

#print axioms scanBound
#print axioms oldMajor
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def eligible (b : ℕ) (g : H → Status) := layer b 2 g ∪ (layer b 3 g ∪ old g b)

theorem member (ok : allowed g b r) : entered g r ⊆ eligible b g := by
  intro j hj
  by_cases two : j ∈ layer b 2 g
  · exact mem_union_left _ two
  by_cases three : j ∈ layer b 3 g
  · exact mem_union_right _ (mem_union_left _ three)
  have dark : j ∉ live g := by
    intro on
    have eq := (mem_filter.mp on).2
    rw [(mem_filter.mp hj).2.1] at eq
    contradiction
  have one := (ok j hj).1
  exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,
    by simp only [mem_union,dark,one,two,three,or_self,not_false_eq_true]⟩))

theorem skip (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H) (V : ℕ → ℚ)
    (missing : ¬ S ⊆ eligible b.val g) : slice g u b m S V = 0 := by
  refine sum_eq_zero fun r hr => ?_
  have off : ¬ allowed g b.val r := by
    intro z
    exact missing (by rw [←(mem_filter.mp hr).2];exact member z)
  rw [whenPaid,if_neg off,zero_mul]

def priceSet (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S * f S.card (S ∩ layer b 2 g).card

theorem bySet (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t)
    (f : ℕ → ℕ → ℚ) (bound : ∀ S ⊆ eligible b.val g,S.card < k →
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) ≤
      f S.card (S ∩ layer b.val 2 g).card) :
    roll g u k b m V ≤ priceSet g u b.val (fun n t => if n < k then f n t else 0) := by
  refine (splitRoll b h m u k V pos).trans ?_
  unfold priceSet
  rw [←sum_subset (subset_univ (eligible b.val g).powerset) (f:=fun S =>
    charge g u b.val S * (if S.card < k then
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0)) ?_]
  · refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ ?_
    · dsimp only
      split
      · exact bound S (mem_powerset.mp hs) ‹_›
      exact le_rfl
    exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
  intro S _ out
  rw [skip _ _ _ _ _ (fun z => out (mem_powerset.mpr z)),ite_self,mul_zero]

#print axioms bySet
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
