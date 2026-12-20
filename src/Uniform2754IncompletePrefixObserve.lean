import Uniform2754IncompletePrefixSource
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

namespace Stem

structure View (j : Fin 44) where
  site : Fin (j.val+2) → Site
  turn : Fin (j.val+1) → Bool
  digit : Fin (j.val+1) → ℕ

def observe (k : Fin 3) (j : Fin 44) (x : Ticket) : View j :=
  ⟨fun i => (Event.path k x).site i.val,fun i => (Event.path k x).dir i.val,
    fun i => Event.digits x i.val⟩

def cell (k : Fin 3) (v : View j) (x : Ticket) := observe k j x = v

theorem cellOpen (v : View j) : Exposed k (j.val+1) (cell k v) := by
  intro a h n x b e
  unfold cell at e ⊢
  refine Eq.trans ?_ e
  unfold observe
  congr 1
  · exact funext fun i => Wide.start k x a b (by omega) (by omega)
  · exact funext fun i => Wide.before x a b (by omega) (by omega)
  funext i
  unfold Event.digits
  rw [Wide.ranks]

theorem cellLoose (v : View j) : loose (PathBill.used (j.val+1)) (cell k v) := by
  intro x y e h m
  unfold cell at m ⊢
  refine Eq.trans ?_ m
  unfold observe
  rw [←samePath k e]
  congr 1
  funext i
  exact (digitEq (x:=x) (y:=y) h (i:=i.val) (by unfold PathBill.used; omega)).symm

#print axioms cellOpen
#print axioms cellLoose
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
