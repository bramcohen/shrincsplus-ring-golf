import Uniform2752LargeFirstObservedAtom
import Uniform2752LargeFirstShiftCost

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

end Tariff
#print axioms Tariff.observed_history
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
