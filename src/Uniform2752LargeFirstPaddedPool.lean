import Uniform2752LargeFirstUnusedBits
import Uniform2752LargeFirstHistoryPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem atom_pad {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (fee : Miss → ℚ)
    (u : Fin (m.val - must f) → Fin 4 → Bool) (v : Fin 4 → Bool) (x : Atoms n L f i m) :
    atom ys b L f i h m fee (x.1,padSamples (f := f) u v x.2) =
      atom ys b L f i h m fee x := by
  simp only [atom,eval_pad]

end Rank

namespace Tariff
open Contacts Paths Batch Cases

abbrev Pads (t : Timeline) (c : Change) :=
  (z : Fin 11) → (Fin ((t.arrivals z).val - must (compulsory c z)) → Fin 4 → Bool) × (Fin 4 → Bool)

def padHistory (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c)
    (x : p.History k t c) : p.History k t c :=
  fun z => ((x z).1,Rank.padSamples (f := compulsory c z) (a z).1 (a z).2 (x z).2)

theorem pad_involutive (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c) :
    Function.Involutive (p.padHistory k t c a) := by
  intro x
  funext z
  exact Prod.ext rfl (Rank.samples_twice (f := compulsory c z) (a z).1 (a z).2 (x z).2)

def padEquiv (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c) :
    Equiv.Perm (p.History k t c) where
  toFun := p.padHistory k t c a
  invFun := p.padHistory k t c a
  left_inv := p.pad_involutive k t c a
  right_inv := p.pad_involutive k t c a

theorem pad_cost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (a : Pads t c) (x : p.History k t c) :
    p.shiftCost k q j t n w c (p.padHistory k t c a x) = p.shiftCost k q j t n w c x := by
  unfold shiftCost
  refine congrArg (fun y => y * p.shiftFactor k q t n) (prod_congr rfl fun z _ => ?_)
  let s := (p.rates k).slots p.initial j z
  exact Rank.atom_pad (Rank.digitsAt z) (targetDirs w z) s.law (compulsory c z)
    (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
    (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z))
    (a z).1 (a z).2 (x z)

theorem pad_sum (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (a : Pads t c) (P : p.History k t c → Prop) :
    (∑ x with P (p.padHistory k t c a x), p.shiftCost k q j t n w c x) =
      ∑ x with P x, p.shiftCost k q j t n w c x := by
  rw [sum_filter,sum_filter]
  let F := fun x => if P x then p.shiftCost k q j t n w c x else 0
  refine Eq.trans ?_ (Equiv.sum_comp (p.padEquiv k t c a) F)
  refine sum_congr rfl fun x _ => ?_
  change _ = if P (p.padHistory k t c a x) then
    p.shiftCost k q j t n w c (p.padHistory k t c a x) else 0
  rw [pad_cost]

end Tariff
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

/-- A tape may be split among several choices of its unused bits. -/
theorem padded_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (a : I → Pads t c) (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D with p.compatible k t r (v i) c (labels i)
      (p.padHistory k t c (a i) x), weight i) ≤ 1) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  refine pool_histories D (fun i x => p.compatible k t r (v i) c (labels i)
    (p.padHistory k t c (a i) x)) weight _ _ _ (by positivity)
    (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0 ?_ budget
  intro i hi
  rw [p.pad_sum k q j t n (Event.path k r) c (a i) (p.compatible k t r (v i) c (labels i))]
  exact p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)

end Tariff
#print axioms Rank.atom_pad
#print axioms Tariff.pad_sum
#print axioms Tariff.padded_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
