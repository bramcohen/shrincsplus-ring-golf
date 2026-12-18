import Uniform2754OutsideTripleInteriorTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
variable {k : Fin 3} {x y : Ticket}

theorem Window.Owner.weaken {m h : ℕ} (fix : Owner.fixed k m x y)
    (le : m ≤ h) (hi : h ≤ 44) : Owner.fixed k h x y :=
  ⟨fix.1,fun i u => fix.2.1 i (le.trans u),Owner.later fix h le hi⟩

theorem Window.Bridge.toOwner {s m : ℕ} (fix : Bridge.fixed k s m x y) :
    Owner.fixed k (s+m) x y :=
  ⟨fix.1.2.1,fun i u => fix.1.2.2 i (Or.inr u),fix.2⟩

namespace Repair.Interior.Traffic
variable {n j : ℕ} {r : Ticket} {a : Bucket n} {i : Fin n}
variable {e : Token} {T : List ℕ} {W : Bucket n → ℚ}
variable (D : Traffic n)

/-- A visit calendar and a terminal segment. Everything after the cut
is fixed as a physical trajectory, including all rank data. -/
structure Retained (j : ℕ) (k : Fin 3) (r : Ticket) (W : Bucket n → ℚ) : Prop where
  nn : ∀ a, 0 ≤ W a
  seen : ∀ a, W a ≠ 0 → D.Live k r a
  stable : ∀ a i x y, Owner.fixed k (min 44 (j+21)) x y →
    (∀ s∈D.times i ∪ D.starts i, Bridge.Visit k s x y) →
    (∀ s∈D.centers i, (Event.path k x).site s = (Event.path k y).site s) →
    W (update a i x) = W (update a i y)

theorem retain (supported : D.Supported k r W) (U : Bucket n → ℚ) (pos : ∀ a,0≤U a)
    (tail : ∀ a i x y, Owner.fixed k (min 44 (j+21)) x y →
      U (update a i x) = U (update a i y)) :
    D.Retained j k r (fun a => W a * U a) where
  nn a := mul_nonneg (supported.nn a) (pos a)
  seen a h := supported.seen a (mul_ne_zero_iff.mp h).1
  stable a i x y h visit cen := congrArg₂ (· * ·)
    (supported.stable a i x y h.1 (Owner.later h 44 (by omega) le_rfl) visit cen)
    (tail a i x y h)

theorem keepSuffix (tight : D.Tight j T) (paid : D.Retained j k r W)
    (mem : e ∈ tokens) (hit : At k j r e (a i)) (ha : W a ≠ 0)
    (fix : Owner.fixed k (min 44 (j+21)) x y)
    (old : ∀ s, s+D.toSchedule.span (j+e.1) i ≤ j+e.1 → Bridge.Visit k s x y)
    (cent : ∀ s, s+D.toSchedule.span (j+e.1) i ≤ j+1+e.1 →
      (Event.path k x).site s = (Event.path k y).site s) (d : Bucket n) :
    W (update d i x) = W (update d i y) := by
  obtain ⟨vis,cen⟩ := D.beforeToken tight (paid.seen a ha) mem hit
  exact paid.stable d i x y fix (fun s hs => old s (vis s hs)) (fun s hs => cent s (cen s hs))

#print axioms keepSuffix
end Repair.Interior.Traffic
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
