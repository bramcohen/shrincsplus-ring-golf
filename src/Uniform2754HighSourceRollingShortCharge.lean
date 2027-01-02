import Uniform2754HighSourceRollingSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
namespace Blend
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
