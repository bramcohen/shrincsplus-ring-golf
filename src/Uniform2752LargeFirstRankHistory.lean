import Uniform2752LargeFirstRankSlice
import Uniform2752LargeFirstObservedHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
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

end Tariff
#print axioms Tariff.encode_history_mask
#print axioms Tariff.encode_history
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
