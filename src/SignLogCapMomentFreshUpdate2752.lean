import SignLogCapMomentFreshClass2752
import SignLogCapMomentKeyRead2752

/-! FreshCutClasses2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}
variable (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m,g) : Sample D) ∈ D)

theorem same_class {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g) (h : D → BitVec 256)
    (e : view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g) :
    liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j ∧
    feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) := by
  have k := (view_iff_kap hl seed).mp e
  have l := (liveAt_class k).trans hl
  exact ⟨l,cut_hb i j _ h k l⟩

theorem update_iff {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g)
    (run : Alias29.U2752.TreeQuery.Tree top)
    (entry : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      EntryGap sk top m tree0 mark0 h)
    (step : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      StepGap sk top m tree0 mark0 h)
    (h : D → BitVec 256) (a : BitVec 256) :
    view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g ↔
      view sk top m tree0 mark0 i (Function.update h (q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g)) a) =
        view sk top m tree0 mark0 i g := by
  rw [view_iff_kap hl seed,view_iff_kap hl seed]
  exact cut_hinv (hD := hD) (sk := sk) (top := top) (m := m)
    (tree0 := tree0) (mark0 := mark0) i j
    (fun x hx => hunread_of_gaps (entry x hx) (step x hx) hx)
    (hkey_of_tree sk run m i) _ ⟨g,rfl,hl⟩ h a

#print axioms same_class
#print axioms update_iff

end FreshCut
end
end Alias29.U2752.LogCap.Price
