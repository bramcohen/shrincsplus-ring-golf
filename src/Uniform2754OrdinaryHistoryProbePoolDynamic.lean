import Uniform2754OrdinaryHistoryProbePoolBoost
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


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

theorem bLow (a : BidRow I p w q) : 0 ≤ a.b := by
  let t : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  exact (a.asBlend t).positive

theorem enough (L : List (BidRow I p w q)) (h : restReady L) :
    ∀ a ∈ L,12*a.b ≤ a.M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro g hg
    rcases List.mem_cons.mp hg with eq|e
    · subst g
      have l : (12:ℚ) ≤ 32+6*((L.length+1:ℕ):ℚ) := by
        linarith [Nat.cast_nonneg (α:=ℚ) (L.length+1)]
      exact (mul_le_mul_of_nonneg_right l (bLow a)).trans h.1
    exact ih h.2 g e

def reserve (a : BidRow I p w q) (L : List (BidRow I p w q)) := a.bump 12 :: prepare L

theorem untouched (v : Vector11 → ℚ) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (prepare L) f=draws v L f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp only [prepare,draws,ih];rfl

theorem samePrice (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (reserve a L) f=draws v (a::L) f := by
  simp only [reserve,draws,untouched]
  rfl

theorem dynamic [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (((reserve a L).map fees).map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have cost : ∀ g ∈ reserve a L,12*g.b ≤ g.M := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl|e
    · rw [bumpB,bumpMass];exact le_max_right _ _
    exact enough _ (prepared L) g e
  have z := charge v tot low left right C (a.bump 12) (prepare L) (prepared L) cost
    (by rw [List.length_cons,count]; exact size)
  simp_rw [←samePrice v a L]
  exact z

#print axioms dynamic
end BidRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
