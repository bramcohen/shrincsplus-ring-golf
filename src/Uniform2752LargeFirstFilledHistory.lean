import Uniform2752LargeFirstNamedPool
import Uniform2752LargeFirstCompletion
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
theorem historyMask_shuffle (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path)
    (c : Change) (y : Shuffle t c) (x : p.History k t c) :
    p.historyMask k t w c (p.padHistory k t c y.2 (p.reorder k t c y.1 x)) =
      p.historyMask k t w c x := by
  funext z
  simp only [historyMask,padHistory,reorder,Rank.eval_pad]
  exact congrArg Prod.fst (Rank.eval_permute (Rank.digitsAt z) (Rank.digitsAt z (x z).1)
    (targetDirs w z) ((p.rates k).law z).support (compulsory c z) (x z).2 (y.1 z))

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem Rank.atom_complete {n : ℕ} (ys : Fin n → Rank.Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (fee : Miss → ℚ)
    (u : Rank.Fill i.1.val (m.val - must f)) (x : Rank.Atoms n L f i m) :
    Rank.atom ys b L f i h m fee (x.1,Rank.completeSamples (f := f) b u x.2) =
      Rank.atom ys b L f i h m fee x := by
  simp only [Rank.atom,Rank.eval_complete]

namespace Tariff
open Contacts Paths Batch Cases

abbrev Fills (t : Timeline) (c : Change) :=
  (z : Fin 11) → Rank.Fill (t.state z.castSucc).1.val
    ((t.arrivals z).val - must (compulsory c z))

def fill (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change) (a : Fills t c)
    (x : p.History k t c) : p.History k t c :=
  fun z => ((x z).1, Rank.completeSamples (f := compulsory c z) (targetDirs w z) (a z) (x z).2)

theorem fill_twice (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change) (a : Fills t c) :
    Function.Involutive (p.fill k t w c a) := by
  intro x
  funext z
  exact Prod.ext rfl (Rank.complete_invol (f := compulsory c z) (targetDirs w z) (a z) (x z).2)

theorem mask_fill (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change)
    (a : Fills t c) (x : p.History k t c) :
    p.historyMask k t w c (p.fill k t w c a x) = p.historyMask k t w c x := by
  funext z
  exact congrArg Prod.fst (Rank.eval_complete (Rank.digitsAt z) (Rank.digitsAt z (x z).1)
    (targetDirs w z) (f := compulsory c z) (a z) (x z).2)

theorem fill_cost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (a : Fills t c) (x : p.History k t c) :
    p.shiftCost k q j t n w c (p.fill k t w c a x) = p.shiftCost k q j t n w c x := by
  unfold shiftCost
  refine congrArg (fun y => y * p.shiftFactor k q t n) (prod_congr rfl fun z _ => ?_)
  let s := (p.rates k).slots p.initial j z
  exact Rank.atom_complete (Rank.digitsAt z) (targetDirs w z) s.law (compulsory c z)
    (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
    (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z)) (a z) (x z)

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
