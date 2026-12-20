import Uniform2754IncompleteTerminalOrdered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
open _root_.Uniform2754.IncompleteEndFold (tableOf freshLaw)

abbrev Choice := Run × ℕ

def old (p : ℕ → ℚ≥0) :=
  outcomes p (fun _ => 1) 0 starters (fun _ => starterValid)

def arrivals (p : ℕ → ℚ≥0) (price : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid tag : Bool) :=
  outcomes p (fun i => if tag then (price i).2 else (price i).1)
    b (incomingSet paid) (fun _ => incomingValid)

def histories (S : Spec) (price : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool)
    (k n j : ℕ) : FamilyOf (Tagged Choice (Chain Choice k) n) :=
  appendNew (incoming (old (S.comp j)) (S.fee j) k) (arrivals (S.comp j) price b paid) n

theorem historiesTable (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (price : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (k n M I R : ℕ) :
    (∑ j ∈ range S.count, (histories S price b paid k n j).mass M I R) =
      (n.factorial : ℚ≥0) * tableOf S price b paid k n M I R := by
  rw [tableOf,mul_sum]
  apply sum_congr rfl
  intro j _
  have one := S.comp_mass hc hr j
  have hg (tag : Bool) : (arrivals (S.comp j) price b paid tag).law =
      freshLaw (S.comp j) (fun i => if tag then (price i).2 else (price i).1) b paid :=
    newLaw _ _ one b paid
  rw [histories,orderedMass (old (S.comp j)) (S.comp j) (oldLaw _),hg,hg]
  rfl

#print axioms historiesTable
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
