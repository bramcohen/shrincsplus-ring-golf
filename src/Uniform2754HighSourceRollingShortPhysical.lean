import Uniform2754HighSourceRollingSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
local instance eqProbeRollingShortReady : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable (r : Ranks J) (S : Finset Probe)
def light (L : List (Blend I p w)) := ∀ a ∈ L, 256*a.b ≤ a.M
theorem readySmall {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)
    (suff : ∀ a : Blend I p w,256*a.b ≤ a.M → ∀ n,
      Signed.Good hit none n (table (entire w) 1033 a.M a.b))
    (L : List (Blend I p w)) (bound : light L) :
    Signed.Ready fire (none,j0) 1 (L.map (price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    have h := bound a List.mem_cons_self
    have tail : light L := fun x hx => bound x (List.mem_cons_of_mem a hx)
    exact ⟨Signed.Good.tagged hit none j0 v tot low (suff a h _) (scope ok).dark sub,ih tail⟩

#print axioms readySmall
end Blend
end Seam
end

section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
local instance eqProbeRollingShortCharge : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable (r : Ranks J) (S : Finset Probe)
theorem invoiceSmall (short : S.card≤37) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Blend I p w)) (bound : light L)
    (special : Blend I p w) (U : Finset Probe) :
    realPrice v r S (special::L) U ≤
    Signed.mix ((special::L).map fees)
      (diff (moment j0 v (recorded w r S) U)) 0 := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  rw [actualEval j0 v r S tot,←transform j0 v (recorded w r S) dark U (special::L)]
  exact Signed.special (recorded w r S) (none,j0) dark (lifts j0 v tot low L)
    (readySmall j0 v tot low (recordsFit w S) (recordsIn w r S)
      (fun a fee => smallMenu w S short a.positive fee) L bound) (special.lift j0 v tot low) U

variable {T : Type} [Fintype T]
theorem pooledSmall (sets : T → Finset Probe) (short : ∀ t,(sets t).card≤37) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,light (L t))
    (special : ∀ t,Blend I p (target t)) (U : T → Finset Probe)
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ A.length → diff (fun i => ∑ t,m t *
      moment j0 v (recorded (target t) (ranks t) (sets t)) (U t) i) j ≤ upper j) :
    (∑ t,m t * realPrice v (ranks t) (sets t) (special t :: L t) (U t)) ≤ Signed.mix A upper 0 := by
  apply averagePrice A rates m pos _ (fun t => moment j0 v
      (recorded (target t) (ranks t) (sets t)) (U t)) _ upper cap
  intro t
  rw [←commonRates t]
  exact invoiceSmall j0 v (ranks t) (sets t) (short t) tot low (L t) (bound t) (special t) (U t)
#print axioms pooledSmall
end Blend
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance eqProbeRollingShortPhysical : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem physicalSmall (short : ∀ t,(S t).card≤37) (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.light (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i) k ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Signed.mix A upper 0 := by
  have h := Blend.pooledSmall (T:=T × (N → Word)) j0 v (fun z => S z.1) (fun z => short z.1) tot low
    (fun z => m z.1 * total (C z.1)) (fun z => mul_nonneg (pos z.1) (totalLow (C z.1)))
    (fun z => target z.1) (fun z => ranks z.1) (fun z => L z.1) (fun z => bound z.1)
    (fun z => special z.1)
    (fun z => rest (ranks z.1) (S z.1) (c z.1) (j z.1) (target z.1) z.2)
    A (fun z => commonRates z.1) rates upper
    (fun k hk => by simp only [Fintype.sum_prod_type];exact cap k hk)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  apply sum_le_sum
  intro t _
  apply le_trans (mul_le_mul_of_nonneg_left
    (price v (ranks t) (S t) (c t) (j t) (need t) low (C t) (special t :: L t)) (pos t))
  simp only [mul_sum,mul_assoc,le_refl]
#print axioms physicalSmall
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
