import ReaderMeasureDescent2752
import Uniform2752FinalPTops2752

/-! Mask descent for the SignerLog.sub rows. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000
attribute [local irreducible] layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)

def decisions (x : D → Ans) : Failures :=
  let L := layoutDeep D
  let W := wfull L (Ut₀ hb C) (Us₀ hb C) (Ub₀ hb C) (Uo₀ hb C)
  ⟨leafField L W x,field L.branch.F W.branch x,field L.suffix.F W.suffix x,
    field L.top.F W.top x⟩

theorem mem_keep_decisions_iff (x : D → Ans) (p : P) :
    p ∈ Short2755.Primary.RootGame.Alias29.Census.keep
      (decisions hb C x).leaf (decisions hb C x).branch
      (decisions hb C x).suffix (decisions hb C x).top ↔
    clearAt hb C p x ∧
      C.ownerExitOne p (ownerCarry hb C p x)
        (fun j => x ((layoutDeep D).leaf.block p j)) := by
  have leaf : p ∈ (decisions hb C x).leaf ↔
      clearAt hb C p x ∧ (Uo₀ hb C).W p x :=
    mem_leafField (layoutDeep D) (Ut₀ hb C) (Us₀ hb C) (Ub₀ hb C) (Uo₀ hb C) x p
  have branch : p.2 ∈ (decisions hb C x).branch ↔ (Ub₀ hb C).W p.2 x := by
    simp only [decisions, wfull, mem_field_branch]
  have suffix : p.2.2 ∈ (decisions hb C x).suffix ↔ (Us₀ hb C).W p.2.2 x := by
    simp only [decisions, wfull, mem_field_suffix]
  have top : p.2.2.2 ∈ (decisions hb C x).top ↔ (Ut₀ hb C).W p.2.2.2 x := by
    simp only [decisions, wfull, mem_field_top]
  have owner : (Uo₀ hb C).W p x ↔
      ¬ C.ownerExitOne p (ownerCarry hb C p x)
        (fun j => x ((layoutDeep D).leaf.block p j)) := by
    change (¬ (p = p ∧ C.ownerExitOne p (ownerCarry hb C p x)
      (fun j => x ((layoutDeep D).leaf.block p j)))) ↔ _
    simp
  simp only [Short2755.Primary.RootGame.Alias29.Census.keep,
    Finset.mem_filter, Finset.mem_univ, true_and, leaf, branch, suffix, top, owner]
  unfold clearAt
  tauto

theorem mem_keep_of_rec0_owner (x : D → Ans) (p : P) {o : Opp 0}
    (h : rec0 hb C p.2 x = some o)
    (one : C.ownerExitOne p (outCarry 0 (by decide) o p.1)
      (fun j => x ((layoutDeep D).leaf.block p j))) :
    p ∈ Short2755.Primary.RootGame.Alias29.Census.keep
      (decisions hb C x).leaf (decisions hb C x).branch
      (decisions hb C x).suffix (decisions hb C x).top := by
  obtain ⟨clear, carry⟩ := clear_ownerCarry_of_rec0 hb C x p h
  exact (mem_keep_decisions_iff hb C x p).mpr ⟨clear,carry.symm ▸ one⟩

def failure := productFail (L2752 D)
  (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
    (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))

theorem at_key (r : RawTable) (sk : SecretKey) (x : D → Ans) :
    failure hb C (r,sk,x) = decisions hb C x := rfl

namespace Replacement
variable {hb C} {x y : D → Ans} (r : Replacement hb C x y)
include r

theorem leaf (p : P) : p ∈ (decisions hb C x).leaf ↔ p ∈ (decisions hb C y).leaf := by
  simp only [decisions,mem_leafField]
  change (clearAt hb C p x ∧ (Uo₀ hb C).W p x) ↔
    (clearAt hb C p y ∧ (Uo₀ hb C).W p y)
  rw [← r.cleared p]
  exact and_congr_right (r.isolated p)

theorem mask_eq : decisions hb C x = decisions hb C y := by
  have l := Finset.ext r.leaf
  have b : (decisions hb C x).branch = (decisions hb C y).branch := by
    ext a
    simp only [decisions,wfull,mem_field_branch]
    exact (r.zero a).1
  have s : (decisions hb C x).suffix = (decisions hb C y).suffix := by
    ext a
    simp only [decisions,wfull,mem_field_suffix]
    exact (r.one a).1
  have t : (decisions hb C x).top = (decisions hb C y).top := by
    ext a
    simp only [decisions,wfull,mem_field_top]
    exact (r.two a).1
  exact congrArg₂ (fun l b => Failures.mk l b (decisions hb C x).suffix
    (decisions hb C x).top) l b |>.trans
    (congrArg₂ (Failures.mk (decisions hb C y).leaf (decisions hb C y).branch) s t)

theorem same_failure (a b : RawTable) (sk tk : SecretKey) :
    failure hb C (a,sk,x) = failure hb C (b,tk,y) := r.mask_eq

#print axioms leaf
#print axioms mask_eq
#print axioms same_failure
end Replacement
#print axioms mem_keep_decisions_iff
#print axioms mem_keep_of_rec0_owner
#print axioms at_key
end
end Uniform2752.Reuse.Mask.LogRows
