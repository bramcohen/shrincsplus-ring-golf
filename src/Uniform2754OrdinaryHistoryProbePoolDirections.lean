import Uniform2754OrdinaryHistoryProbePoolChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def heights : ℕ → ℕ → List ℕ
  | _,0 => []
  | t,n+1 => (45-t) :: heights (t+1) n

def strand : ℕ → List Bool → RimArithmetic.Cut → Result → ℚ
  | _,[],u,g => g [] u 0
  | t,b::bs,u,g => RimArithmetic.rationalDirection (45-t) u b
      fun s v i => strand (t+1) bs v (fun p z j => g (s::p) z (i+j))

def bits (w : Path) : ℕ → ℕ → List Bool
  | _,0 => []
  | t,n+1 => w.dir t :: bits w (t+1) n

theorem strandEq (w : Path) (t n : ℕ) (u : RimArithmetic.Cut) (g : Result) :
    strand t (bits w t n) u g = fixed w t n u g := by
  induction n generalizing t u g with
  | zero => rfl
  | succ n ih => simp only [bits,strand,fixed,ih]

theorem treeSum {A : Type} (X : Finset A) (r n : ℕ) (g : A → RimArithmetic.Branch → ℚ) :
    RimArithmetic.rationalTree r n (fun p => ∑ x ∈ X,g x p) =
      ∑ x ∈ X,RimArithmetic.rationalTree r n (g x) := by
  simp only [treeEqRat false,mul_sum]
  rw [sum_comm]

theorem slotSum {A : Type} (X : Finset A) (h : ℕ) (b : Bool) (u : RimArithmetic.Cut)
    (g : A → RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℚ) :
    RimArithmetic.rationalDirection h u b (fun s v i => ∑ x ∈ X,g x s v i) =
      ∑ x ∈ X,RimArithmetic.rationalDirection h u b (g x) := by
  have hcut : cut (fun b => if b then u.2 else u.1)=u := rfl
  rw [←hcut]
  simp only [directedRat,mul_sum]
  rw [sum_comm]

theorem pooled (t n : ℕ) (u : RimArithmetic.Cut) (g : Result) :
    RimArithmetic.rationalSlots (heights t n) u g =
      ∑ ys ∈ Seam.Tree.words n,strand t ys u g := by
  induction n generalizing t u g with
  | zero => simp [RimArithmetic.rationalSlots,heights,Seam.Tree.words,strand]
  | succ n ih =>
    rw [heights,RimArithmetic.rationalSlots,Seam.Tree.words,Seam.Tree.extend,
      sum_union (Seam.Tree.distinct _ _),sum_map,sum_map]
    have h (b : Bool) : RimArithmetic.rationalDirection (45-t) u b
        (fun s v i => RimArithmetic.rationalSlots (heights (t+1) n) v (fun p z j => g (s::p) z (i+j))) =
        ∑ ys ∈ Seam.Tree.words n,strand t (branch b ys) u g := by
      simp only [branchApply,strand,ih]
      exact slotSum _ _ _ _ (fun ys s v i => strand (t+1) ys v (fun p z j => g (s::p) z (i+j)))
    exact congrArg₂ (·+·) (h false) (h true)
#print axioms pooled

theorem pooledPhysical (t n : ℕ) (lo : 36 ≤ t) (hi : t+n ≤ 44) (U : Rim.Span)
    (w : List Bool → Path) (cover : ∀ ys ∈ Seam.Tree.words n,bits (w ys) t n=ys)
    (g : Result) :
    RimArithmetic.rationalSlots (heights t n) (cut U) g =
      ∑ ys ∈ Seam.Tree.words n,∑ D ∈ (stack (w ys) t n).powerset,(-1:ℚ)^D.card *
        read (w ys) t g (Rim.compile (w ys) (Rim.decode D) t n U) := by
  rw [pooled]
  apply sum_congr rfl
  intro ys hy
  have p := strandEq (w ys) t n (cut U) g
  rw [cover ys hy] at p
  exact p.trans (fixedEq (w ys) t n lo hi U g)
#print axioms pooledPhysical
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
