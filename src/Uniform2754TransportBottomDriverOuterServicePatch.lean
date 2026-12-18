import Uniform2754TransportBottomDriverOuterServiceSlots
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def patch (V : Table) (p : Place) (k : Cell) := if owner k = p then V k else U k
theorem patch_all (V : Table) : readAll (patch U V) = V := by
  funext k; simp only [readAll,patch,if_true]
def kept (V : Table) (n : ℕ) :=
  ∀ k, (∀ d i, (assignment c ss U n).key d i ≠ some k) → V k = U k
variable (V : Table) (keep : kept c ss U V n)
include keep
theorem unchanged (k : Cell) (hk : ¬LocalKey k) : V k = U k :=
  keep k (fun t i h => hk (generated c ss U t i k h).1)
theorem agreed (p : Place) (k : Cell) (hk : ¬LocalKey k) : patch U V p k = U k := by
  simp only [patch,unchanged c ss U V keep k hk,ite_self]
theorem patch_safe (p : Place) (y : (core c (ss p) p).Outcome)
    (h : (core c (ss p) p).actual U (ss p).fuel y) :
    let z := core c (ss p) p
    AgreesOff z.layout U (patch U V p) (z.menus U y h) (z.study U y h) := by
  intro z k hk
  unfold patch
  split
  · rename_i e
    apply keep
    intro t i hkey
    obtain ⟨_,q,g⟩ := generated c ss U t i k hkey
    rw [e] at g
    obtain ⟨y',h',_,v⟩ := g
    have he := Option.some.inj (h.1.symm.trans h'.1)
    subst y'
    exact hk v
  rfl

theorem patch_idle (p : Place) (h : ¬∃ y, (core c (ss p) p).actual U (ss p).fuel y) :
    patch U V p = U := by
  funext k
  unfold patch
  split
  · rename_i e
    apply keep
    intro t i hkey
    obtain ⟨_,q,g⟩ := generated c ss U t i k hkey
    rw [e] at g
    obtain ⟨y,hy,_⟩ := g
    exact h ⟨y,hy⟩
  rfl
theorem patch_actual (p : Place) (y : (core c (ss p) p).Outcome) :
    (core c (ss p) p).actual V (ss p).fuel y ↔
    (core c (ss p) p).actual (patch U V p) (ss p).fuel y := by
  have e := actual_iff U (patch U V) (agreed c ss U V keep) (ss p).m p
    (ss p).key (ss p).policy (ss p).fuel y
  rw [patch_all] at e
  exact e
theorem patch_mask : actualMask c ss V = actualMask c ss U := by
  have e := mask_eq U (patch U V) (agreed c ss U V keep) c ss
  rw [patch_all] at e
  rw [e]
  funext p
  apply propext
  by_cases hy : ∃ y, (core c (ss p) p).actual U (ss p).fuel y
  · obtain ⟨y,h⟩ := hy
    have e := @Config.conserve
    simp only [Config.good,successes,mem_filter,mem_univ,true_and] at e
    simp only [vector,actualMask,bits,Config.good,successes,mem_filter,mem_univ,true_and]
    exact iff_of_true (e (core c (ss p) p) U y h (patch U V p) (patch_safe c ss U V keep p y h) n).1 ⟨y,h⟩
  unfold vector
  rw [patch_idle c ss U V keep p hy]
  rfl
#print axioms patch_safe
#print axioms patch_mask
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
