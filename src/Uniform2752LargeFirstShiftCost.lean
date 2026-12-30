import Uniform2752LargeFirstAgeBill
import Uniform2752LargeFirstTrajectories

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases

def targetDirs (w : Path) : Directions :=
  fun z i => w.dir (Front.slot z i)

def shiftFactor (p : Tariff) (k : Fin 3) (q : ℕ) (t : Timeline) (n : ℕ) :=
  ((p.terminalRate t : ℚ) / 2048)^n *
    (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ)

def shiftCost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (x : p.History k t c) :=
  (∏ z, p.blockCost k j t (targetDirs w) c z (x z)) * p.shiftFactor k q t n

theorem shift_cost_sum (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (dirs : Directions) :
    (∑ x, p.shiftCost k q j t n w c x) = p.shiftPrice k q j t dirs n c := by
  have eq (z : Fin 11) : (∑ x, p.blockCost k j t (targetDirs w) c z x) =
      p.entry k j t dirs z (compulsory c z) (erased c z) := by
    have replaceDirs : p.entry k j t dirs z = p.entry k j t (targetDirs w) z := by
      funext a b
      simp only [entry,Rank.direct_eq]
    rw [replaceDirs]
    unfold blockCost entry
    dsimp only
    exact Rank.sum_atom ..
  unfold shiftCost
  rw [← sum_mul,← Fintype.prod_sum (p.blockCost k j t (targetDirs w) c)]
  simp only [eq]
  exact Cases.product (p.entry k j t dirs) (p.shiftFactor k q t n) c

theorem shiftCost_nonneg (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (x : p.History k t c) :
    0 ≤ p.shiftCost k q j t n w c x := by
  unfold shiftCost shiftFactor
  exact mul_nonneg (prod_nonneg fun z _ => p.blockCost0 k j t (targetDirs w) c z (x z))
    (by positivity)

end Tariff
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large BoundaryFrame
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)

theorem covers_histories {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → Shift,
        let D := routes.filter fun xs => triple xs = b
        let F := routeAt P k j t S K (termList K q z u d) δ
        let price := fun (r : Ticket) (c : Change) => ∑ x, p.shiftCost k q j t n.val (Event.path k r) c x
        (∀ r, Front.ageBill D nearTag F 0 r ≤ p.initial.zero * price r .normal) ∧
        ∀ a : Fin 6, ∀ r, Front.ageBill D nearTag F (a.val+1) r ≤
          p.initial.mass a * avg (fun exit =>
            price r (scan (withExit (Event.path k r) j (a.val+1) exit) (a.val+1) j))) :
    p.covers P k e j b := by
  refine covers_grouped p P k e j b hj vz book K hu check ?_
  intro t ht S hs n δ
  let dirs : Directions := fun _ _ => false
  refine ⟨dirs,?_⟩
  have h := cap t ht S hs n δ
  have eq (w : Path) (c : Change) := shift_cost_sum p k q j t n.val w c dirs
  simpa only [eq] using h

end Tariff
#print axioms Tariff.shift_cost_sum
#print axioms Tariff.shiftCost_nonneg
#print axioms Tariff.covers_histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
