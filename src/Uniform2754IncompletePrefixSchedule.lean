import Uniform2754IncompletePrefixCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix

structure Stem (q : ℕ) where
  Q : Ticket → Prop
  H : Family q
  f : FrameOf
  g : ℤ

namespace Stem
variable {u : Stem q} {s : Finset Spot} {h B : ℕ}

def box (u : Stem q) (a : ↥s ↪ Fin q) (w : ℚ≥0) : PrefixBox q :=
  ⟨u.Q,u.H,u.f,u.g,OrbitLimits.Suffix.schedule a,w⟩

structure Known (u : Stem q) (k : Fin 3) (t : ℕ) : Prop where
  target : Exposed k t u.Q
  helpers : ∀ i, Exposed k (t+11) (u.H i)
  ranks : loose (PathBill.used t) u.Q
  prior : ∀ i, loose (PathBill.used t) (u.H i)

theorem Known.ready (m : Known u k t) (a : ↥s ↪ Fin q) (w : ℚ≥0) :
    PathBill.Ready (u.box a w) k t := ⟨m.target,m.ranks,m.prior⟩

theorem Known.visible (m : Known u k t) (a : ↥s ↪ Fin q) (w : ℚ≥0)
    (sub : s ⊆ slotsHere u.g h) (stop : t+11+h ≤ 46) (short : h ≤ 10)
    (allowed : Route.allowed t (.cut B)) : Visible k t B (u.box a w) := by
  have l := cut_lag allowed
  have le : PathBill.used t ≤ B/4 := by unfold PathBill.used; omega
  refine ⟨m.helpers,fun i => ?_,fun i => ?_,m.target,?_,?_⟩
  · have hi := scheduleTime a sub i
    change t+11+OrbitLimits.Suffix.stamp (OrbitLimits.Suffix.schedule a) i ≤ 46
    omega
  · change OrbitLimits.Suffix.stamp (OrbitLimits.Suffix.schedule a) i ≤ 9
    unfold OrbitLimits.Suffix.stamp
    cases eq : OrbitLimits.Suffix.schedule a i with
    | none => decide
    | some z =>
      obtain ⟨p,_,rfl⟩ := (scheduleIff a i z).mp eq
      have := ((slotsMem _).mp (sub p.property)).1
      dsimp only
      omega
  · exact fun x y e r => m.ranks x y e (fun i hi => r i (hi.trans_le le))
  exact fun j x y e r => m.prior j x y e (fun i hi => r i (hi.trans_le le))

#print axioms Known.visible
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
