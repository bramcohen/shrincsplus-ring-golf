import Uniform2752InteriorBandHeadFinish
import Uniform2752InteriorBandRank
import Uniform2752InteriorBandMatchPaid
import Uniform2752InteriorBandDiscount
import Uniform2752InteriorBandAllowances
import Uniform2752InteriorBandPhysicalBill
import Uniform2752InteriorBandFreshBasic
import Uniform2752InteriorBandExclusion

open scoped Classical
set_option autoImplicit false

/-! InteriorHistory2752 §5. Impossible destinations have no incoming
excess. The distinguished quote need only pay attainable heads. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

def prune (M : Model ι ρ) (live : ι → Prop) : Model ι ρ :=
  { M with δ := fun x y => if live y then M.δ x y else 0 }

theorem Hyp.prune (h : M.Hyp H P) (live : ι → Prop) :
    (M.prune live).Hyp H P := by
  refine ⟨h.B0,h.κ0,?_,h.a0,h.Y0,h.mon,h.sel⟩
  intro x y
  change 0 ≤ if live y then M.δ x y else 0
  split
  · exact h.δ0 _ _
  · exact le_rfl

theorem prune_delta (live : ι → Prop) (t : ρ) (y : ι) :
    (M.prune live).Δ t y = if live y then M.Δ t y else 0 := by
  by_cases hy : live y
  · rw [if_pos hy]
    unfold Δ
    refine sum_congr rfl fun x _ => ?_
    change M.a x * (if live y then M.δ x y else 0) = M.a x * M.δ x y
    rw [if_pos hy]
  · rw [if_neg hy]
    unfold Δ
    refine sum_eq_zero fun x _ => ?_
    change M.a x * (if live y then M.δ x y else 0) = 0
    rw [if_neg hy,mul_zero]

def cutQuote (live win : ι → Prop) (d : ι → ℚ) (y : ι) :=
  if live y ∧ win y then d y else 0

/-- Isolate the finite sum in the payment theorem. -/
def RankedFee (M : Model ι ρ) (v : ρ) (R : Finset ρ) (r fee : ℚ) (d : ι → ℚ) :=
  ∀ c, M.ok R c → ∀ K ⊆ M.nonheads R c,
    ∑ cv ∈ univ.filter (M.compat v R c) with heads (M.nonheads R c) cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, d y / M.B

theorem RankedFee.cut {R : Finset ρ} {r fee : ℚ} {d : ι → ℚ}
    (pay : M.RankedFee v R r fee d) (live win : ι → Prop)
    (window : ∀ m ∈ M.Mon v, ∀ x ∈ m, ∀ y, ¬win y → M.δ x y = 0) :
    (M.prune live).RankedFee v R r fee (cutQuote live win d) := by
  intro c ok K sub
  by_cases all : ∀ y ∈ K, live y ∧ win y
  · refine le_trans (le_of_eq ?_) ((pay c ok K sub).trans (le_of_eq ?_))
    · refine sum_congr rfl fun cv _ => ?_
      have eq : (∏ y ∈ K, (M.prune live).edge (cv.2 y) y) =
          ∏ y ∈ K, M.edge (cv.2 y) y := by
        refine prod_congr rfl fun y hy => ?_
        cases e : cv.2 y <;> simp [edge,prune,(all y hy).1]
      rw [eq]
      rfl
    · exact congrArg (fee * ·) (prod_congr rfl fun y hy => by
        simp [cutQuote,all y hy,prune])
  push Not at all
  obtain ⟨y,hy,bad⟩ := all
  have cut : cutQuote live win d y = 0 := if_neg (fun h => bad h.1 h.2)
  rw [prod_eq_zero hy (by rw [cut,zero_div]),mul_zero]
  apply le_of_eq
  refine sum_eq_zero fun cv mem => ?_
  obtain ⟨mem,eq⟩ := mem_filter.mp mem
  have compat := (mem_filter.mp mem).2
  have head : cv.2 y ≠ none := (mem_filter.mp (eq.symm ▸ hy :
      y ∈ heads ((M.prune live).nonheads R c) cv)).2
  have zero : (M.prune live).edge (cv.2 y) y = 0 := by
    cases he : cv.2 y with
    | none => exact (head he).elim
    | some x =>
      have hx := (compat.1.2.1 y x he).1
      by_cases ly : live y
      · simp [edge,prune,ly,window _ compat.1.1 x hx y (bad ly)]
      · simp [edge,prune,ly]
  have pzero : (∏ z ∈ K, (M.prune live).edge (cv.2 z) z) = 0 :=
    by apply prod_eq_zero hy; exact zero
  rw [pzero,mul_zero]

#print axioms Hyp.prune
#print axioms prune_delta
#print axioms RankedFee.cut
end

/-! Apply the staged elimination directly to a history sum. The falling
cap is required only on first monomials. -/
noncomputable section
open Finset
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

variable {L R : Finset ρ} {b direct : ι → ℚ} {r fee : ℚ} {rank : ι → ℕ}

theorem RankedFee.sweep (pay : M.RankedFee v R r fee direct) (h : M.Hyp H P)
    (left : ∀ t ∈ L, t < v) (right : ∀ t ∈ R, v < t)
    (b0 : ∀ y, 0 ≤ b y) (d0 : ∀ y, 0 ≤ direct y) (f0 : 0 ≤ fee)
    (budget : ∀ y, b y + (∑ t ∈ L, M.Δ t y) + direct y + (∑ t ∈ R, M.Δ t y) ≤ P y)
    (number : ∀ m ∈ M.Mon v, Set.BijOn rank m (range m.card))
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ m, b y + (∑ t ∈ L, M.Δ t y) ≤ max (r - rank y) 0) :
    M.total (L ∪ insert v R) b ≤ (∏ t ∈ L, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ M.Y, P y / M.B)) := by
  refine staged h L R left right b direct fee b0 d0 f0 budget ?_
  intro c ok
  exact of_ranked h
    (fun s => add_nonneg (b0 s) (sum_nonneg fun t _ => Δ_nonneg h t s))
    (fun cv hc => number _ (mem_filter.mp hc).2.1.1)
    (fun cv hc => cap _ (mem_filter.mp hc).2.1.1) (pay c ok)

#print axioms RankedFee.sweep
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model

/-! The numerical direct table pays only offsets 10 to 19. Earlier
values of rho need no budget: every first edge there is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim
noncomputable section

variable {ι : Type} [Fintype ι] {f : Frame} {L : Layout ι}

def window (f : Frame) (y : Site) : Prop := 10 ≤ f.offset y ∧ f.offset y ≤ 19

theorem first_window (eq : f.t = L.first) (m : Finset ι) (hm : m ∈ L.model.Mon L.first)
    (x : ι) (hx : x ∈ m) (y : ι) (out : ¬f.window (L.atSite y)) :
    L.model.δ x y = 0 := by
  by_contra nz
  have own : (L.atSite x).role.root = some f.t := by
    rw [eq]
    exact L.owner hm hx
  have lag := (donor_window (x := L.atSite x) (y := L.atSite y) own nz).2
  apply out
  unfold window offset
  have early := f.early
  split at lag
  · rename_i g
    rw [g,Role.date] at lag ⊢
    omega
  · omega

theorem payment_cut {D : Finset Slot} {triple : Bool} {fee r : ℚ}
    (eq : f.t = L.first) (pay : f.Payment L D triple fee r) (live : ι → Prop) :
    (L.model.prune live).RankedFee L.first D r fee
      (Model.cutQuote live (fun y => f.window (L.atSite y))
        (fun y => f.quote triple (L.atSite y))) := by
  have original : L.model.RankedFee L.first D r fee
      (fun y => f.quote triple (L.atSite y)) := pay
  exact original.cut live _ (first_window eq)

#print axioms first_window
#print axioms payment_cut
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame

/-! Keep the entire numerical first allowance when pricing ordinary
transport. It pays both the quote and the separate exit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : Layout ι} {f : Frame}
    {I : Inputs} {K : Consts} {triple : Bool}

theorem split_fee (j : I.j = f.t.val) (table : I.direct = allowances triple)
    (y : Site) :
    directFee I y.role.date =
      (if f.window y then f.quote triple y else 0) + exitUnit triple (f.offset y) := by
  have win : (I.j + 10 ≤ y.role.date ∧ y.role.date ≤ I.j + 19) ↔ f.window y := by
    unfold window offset
    omega
  unfold directFee
  simp only [win]
  by_cases h : f.window y
  · rw [if_pos h,if_pos h,← allowance_quote f triple y h.1 h.2,table,j]
    rfl
  · have no : ¬(12 ≤ f.offset y ∧ f.offset y < (if triple then 14 else 18)) := by
      unfold window at h
      split <;> omega
    rw [if_neg h,if_neg h,exitUnit,if_neg no,add_zero]

theorem ordinary_transport {A R : Finset Slot} (left : ∀ t ∈ A, t < L.first)
    (right : ∀ t ∈ R, L.first < t) (y : ι) :
    (∑ t ∈ A, L.model.Δ t y) + (∑ t ∈ R, L.model.Δ t y) ≤
      L.transport (A ∪ R) L.donor y := by
  have dis : Disjoint A R := disjoint_left.mpr fun t ha hr => (left t ha).not_ge (right t hr).le
  have out : L.first ∉ A ∪ R := fun h => (mem_union.mp h).elim
    (fun ha => lt_irrefl _ (left _ ha)) (fun hr => lt_irrefl _ (right _ hr))
  have bound := L.incoming (A ∪ R) L.donor y (fun _ _ _ _ => le_rfl)
  rwa [Layout.firstFee,if_neg out,zero_add,sum_union dis] at bound

def localBase (I : Inputs) (triple : Bool) (s : ℕ) (z : Bool) (d : ℕ) : ℚ :=
  max (value (basic I.u I.q s) - d) 0 + (extra I s z : ℚ) + exitUnit triple (s-I.j)

theorem live_budget {A R : Finset Slot} (left : ∀ t ∈ A, t < L.first)
    (right : ∀ t ∈ R, L.first < t) (j : I.j = f.t.val) (table : I.direct = allowances triple)
    (pos : Positive K I) (y : ι) (s b flag d : ℕ) (z : Bool) (v : List (List ℕ))
    (date : (L.atSite y).role.date = s) (live : 1024 < I.u * 2^s) (small : d < I.q)
    (transport : L.transport (A ∪ R) L.donor y ≤
      (fast (I.tables z) z (incoming v s b flag z) : ℚ) / K.alpha) :
    localBase I triple s z d + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ (site K I v s b flag z : ℚ) / K.u - d := by
  have fee := split_fee j table (L.atSite y)
  unfold offset at fee
  rw [date,← j] at fee
  have db : (d : ℚ) ≤ value (basic I.u I.q s) := by
    rw [Labels.Fresh.basic_max pos.u live]
    exact (Nat.cast_le.mpr small.le).trans (le_max_left _ _)
  unfold localBase
  rw [max_eq_left (sub_nonneg.mpr db)]
  have inc := (ordinary_transport left right y).trans transport
  linarith only [fee,inc,site_bill pos v s b flag z live]

#print axioms split_fee
#print axioms ordinary_transport
#print axioms live_budget
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
