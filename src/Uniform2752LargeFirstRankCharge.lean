import Uniform2752LargeFirstObservedAtom
import Uniform2752LargeFirstShiftCost
import Uniform2752LargeFirstRankSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

section
variable {q : ℕ}

def observedAt (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (w : Path) (c : Change)
    (z : Fin 11) (u : Ranks z) (M : Miss) (f : Option (Fin 4)) : Prop :=
  let s := (p.rates k).slots p.initial j z
  let i := t.state z.castSucc
  let h := t.state z.succ
  let fee := s.toll j z i h (erased c z)
  ∃ x : Rank.Atoms (Paths.radix z.val) s.law f i (t.arrivals z),
    x.1 = u ∧ Rank.atom (Rank.digitsAt z) (targetDirs w z) s.law f i h (t.arrivals z) fee x =
      Rank.fixedCost s.law f i (t.arrivals z) * fee M

def observedCost (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (z : Fin 11) (M : Miss) :=
  let s := (p.rates k).slots p.initial j z
  Rank.fixedCost s.law (compulsory c z) (t.state z.castSucc) (t.arrivals z) *
    s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) M

theorem observed_history (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (u : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    ∃ x : p.History k t c, ∀ z, (x z).1 = u none z ∧
      p.blockCost k j t (targetDirs (Event.path k r)) c z (x z) =
        p.observedCost k j t c z (tapeMask (bundle45 k v) (Event.path k r) u z) := by
  have block (z : Fin 11) : p.observedAt k j t (Event.path k r) c z (u none z)
      (tapeMask (bundle45 k v) (Event.path k r) u z) (compulsory c z) := by
    obtain ⟨hf,eq,ok⟩ := fits z
    obtain ⟨a,b,d⟩ := counts z
    rw [← eq]
    let s := (p.rates k).slots p.initial j z
    exact observed_atom k r v u z s.law (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
      (labels z) (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z)) a b d hf ok
  exact ⟨fun z => (block z).choose,fun z => (block z).choose_spec⟩
end

section
variable {q : ℕ}

/-- Evaluated misses before removing any free turn from the toll. -/
def historyMask (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change)
    (x : p.History k t c) (z : Fin 11) : Miss :=
  (Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (x z).1) (targetDirs w z)
    ((p.rates k).law z).support (compulsory c z) (x z).2).1

def encodedAt (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (w : Path) (c : Change)
    (z : Fin 11) (C : ℕ → Finset (Fin q)) (r : Ticket) (v : Fin q → Tape45 (Event.width k)) (fLabel : Option (Fin q)) (M : Pool (Option (Fin q)) Ranks → Miss) (f : Option (Fin 4)) : Prop :=
  let s := (p.rates k).slots p.initial j z
  let i := t.state z.castSucc
  let h := t.state z.succ
  let fee := s.toll j z i h (erased c z)
  ∃ e : Pool (Option (Fin q)) Ranks → Rank.Atoms (Paths.radix z.val) s.law f i (t.arrivals z),
    (∀ u u', e u = e u' → ∀ l ∈ carrier C, u (some l) z = u' (some l) z) ∧
    (∀ u, tracks k r v z fLabel (L := s.law) (a := f) (i := i) (m := t.arrivals z) (e u)) ∧
    ∀ u, (e u).1 = u none z ∧
      (Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (e u).1) (targetDirs w z)
        s.law.support f (e u).2).1 = M u ∧
      Rank.atom (Rank.digitsAt z) (targetDirs w z) s.law f i h (t.arrivals z) fee (e u) =
      Rank.fixedCost s.law f i (t.arrivals z) * fee (M u)

theorem encode_history_mask (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (b : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    let S := Refresh.participants k (tapeBucket k r v b) r
    ∃ E : Slice (Group S) Ranks → p.History k t c, Function.Injective E ∧
      ∀ w z, tracks k r v z (labels z) (L := (p.rates k).law z)
        (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (E w z) ∧ (E w z).1 = w z none ∧
        p.historyMask k t (Event.path k r) c (E w) z =
          tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z ∧
        p.blockCost k j t (targetDirs (Event.path k r)) c z (E w z) =
          p.observedCost k j t c z
            (tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z) := by
  intro S
  have block (z : Fin 11) : p.encodedAt k j t (Event.path k r) c z
      (Refresh.sameSite (bundle45 k v) (Event.path k r) z)
      r v (labels z) (fun u => tapeMask (bundle45 k v) (Event.path k r) u z) (compulsory c z) := by
    obtain ⟨hf,eq,ok⟩ := fits z
    obtain ⟨a,b,d⟩ := counts z
    rw [← eq]
    let s := (p.rates k).slots p.initial j z
    exact encode_atom_mask k r v z s.law (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
      (labels z) (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z)) a b d hf ok
  let E (u : Pool (Option (Fin q)) Ranks) : p.History k t c := fun z => (block z).choose u
  refine ⟨fun w => E (insertAt (label S) b w),slice_injective S b E ?_,?_⟩
  · intro u u' eq z
    have same : (block z).choose u = (block z).choose u' := congrFun eq z
    have he := (block z).choose_spec
    constructor
    · exact (he.2.2 u).1.symm.trans ((congrArg Prod.fst same).trans (he.2.2 u').1)
    · unfold S
      rw [tape_carrier]
      exact he.1 u u' same
  · intro w z
    obtain ⟨first,mask,cost⟩ := (block z).choose_spec.2.2 (insertAt (label S) b w)
    have read := congrFun (congrFun (read_insert (label S) (Refresh.distinct S) b w) z) none
    exact ⟨(block z).choose_spec.2.1 _,first.trans read,mask,cost⟩

theorem encode_history (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (b : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    let S := Refresh.participants k (tapeBucket k r v b) r
    ∃ E : Slice (Group S) Ranks → p.History k t c, Function.Injective E ∧
      ∀ w z, tracks k r v z (labels z) (L := (p.rates k).law z)
        (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (E w z) ∧ (E w z).1 = w z none ∧
        p.blockCost k j t (targetDirs (Event.path k r)) c z (E w z) =
          p.observedCost k j t c z
            (tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z) := by
  intro S
  obtain ⟨E,inj,he⟩ := p.encode_history_mask k j t r v b c labels counts fits
  exact ⟨E,inj,fun w z => ⟨(he w z).1,(he w z).2.1,(he w z).2.2.2⟩⟩
end

variable {q : ℕ}

def compatible (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) : Prop :=
  ∀ z, tracks k r v z (labels z) (L := (p.rates k).law z)
    (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (x z)

theorem rank_charge (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (n : ℕ)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    (∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.observedCost k j t c z (tapeMask (bundle45 k v) (Event.path k r) u z)) *
          p.shiftFactor k q t n) * (rankVolume t : ℚ) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x with p.compatible k t r v c labels x, p.shiftCost k q j t n (Event.path k r) c x := by
  let b : Pool (Option (Fin q)) Ranks := fun _ z => ⟨0,(Paths.limits z.val).1⟩
  let F := fun (_ : Vector11) (M : Fin 11 → Miss) =>
    (∏ z, p.observedCost k j t c z (M z)) * p.shiftFactor k q t n
  refine le_trans (tape_rank_sum k r v b t counts F).le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨E,inj,he⟩ := p.encode_history k j t r v b c labels counts fits
  letI : DecidableEq (p.History k t c) := Classical.typeDecidableEq _
  have sub : univ.image E ⊆ univ.filter (p.compatible k t r v c labels) := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,fun z => (he w z).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => p.shiftCost_nonneg k q j t n (Event.path k r) c x))
  rw [sum_image inj.injOn]
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  unfold shiftCost F
  exact congrArg (fun y => y * p.shiftFactor k q t n)
    (prod_congr rfl fun z _ => (he w z).2.2.symm)

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
