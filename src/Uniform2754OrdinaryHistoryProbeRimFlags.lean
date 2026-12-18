import Uniform2754OrdinaryHistoryProbeRimCross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

abbrev Span := Bool → ℕ
def flagged (U : Span) (x : Site) (n : ℕ) (y : Site) :=
  ∃ b,n < U b ∧ y=mark x n (offset n b)

theorem smallOffset (n : ℕ) (r : Bool) : offset n r ≤ 2^n := by
  cases r <;> simp [offset]

theorem inherits (U : Span) (x : Site) (b : Bool) (h : n+1 ≤ 9) (k : j ≤ 2^n) :
    flagged U x (n+1) (mark (step x b) n j) ↔ n < U b-1 ∧ j=offset n b := by
  rw [above]
  have m : offset n b + j ≤ 2^(n+1) := by
    have q := smallOffset n b
    rw [pow_succ];omega
  constructor
  · rintro ⟨r,u,p⟩
    have z := distinct h m (smallOffset _ _) p
    have l : 0 < (2:ℕ)^n := by positivity
    cases b <;> cases r <;> simp [offset,pow_succ] at z u ⊢ <;> omega
  rintro ⟨l,rfl⟩
  exact ⟨b,by omega,by cases b <;> simp [offset,pow_succ] <;> ring⟩

theorem joins (X : Leaves) (t : ℕ) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (k : j ≤ 2^n) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    visits X t (step x (!b)) n (mark (step x b) n j) ↔
      n < Seam.Tree.reach X b ∧ j=offset n (!b) := by
  have p := flank X t (step x (!b)) b len (by omega)
  constructor
  · rintro ⟨ys,g,q⟩
    obtain ⟨i,lo,e⟩ := within (len ys g) t (step x (!b))
    obtain ⟨v,rfl⟩ := (crossing _ h x b j i k lo).mp (q.symm.trans e)
    exact ⟨p.mp ⟨ys,g,e⟩,v⟩
  rintro ⟨l,rfl⟩
  rw [(crossing _ h x b _ _ (smallOffset _ (!b)) (smallOffset _ b)).mpr ⟨rfl,rfl⟩]
  exact p.mpr l
#print axioms inherits
#print axioms joins
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
