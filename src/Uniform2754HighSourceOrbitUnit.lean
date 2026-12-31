import Uniform2754HighSourceOrbitAxes
import Uniform2754HighSourceOrbitFlat
import Uniform2754HighSourceOrbitMask
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
local instance eqProbeOrbitUnit : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] [DecidableEq J] (j0 : J) (v : J → ℚ)

def vertexLaw (w : Path) :=
  Signed.tag none j0 v (table (entire w) 1033 1 radius)

omit [Fintype J] in theorem vertexEq (w : Path) :
    Signed.adjust (none,j0) (homogeneous j0 v w) (1-2048*radius,2048*radius)=vertexLaw j0 v w := by
  funext a
  rcases a with ⟨_|x,j⟩
  · by_cases e : j=j0
    · subst j
      simp only [vertexLaw,Signed.tag,table,Signed.signed,model,Signed.conditional,
        Signed.adjust,homogeneous,if_true]
      ring
    simp [vertexLaw,Signed.tag,table,Signed.signed,model,Signed.conditional,
      Signed.adjust,homogeneous,e]
  simp [vertexLaw,Signed.tag,table,Signed.signed,model,Signed.conditional,
    Signed.adjust,homogeneous]
  ring

theorem unitRate (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j) (w : Path) (r : Ranks J)
    (S U : Finset Probe) (short : S.card≤37) (h : ℕ) :
    atRate radius (moment j0 v (recorded w r S) U) h ≤ 1 := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  have z := Signed.collect (recorded w r S) (none,j0) dark (homogeneous j0 v w)
    (List.replicate h (1-2048*radius,2048*radius)) U
  rw [List.map_replicate,vertexEq] at z
  unfold atRate moment
  rw [←z]
  let a := vertexLaw j0 v w
  have good (j : ℕ) : Signed.Good (recorded w r S) (none,j0) j a :=
    Signed.Good.tagged _ none j0 v tot low
      (smallMenu w S short (b:=radius) (M:=1) (by norm_num [radius]) (by norm_num [radius]) j)
      (scope (recordsFit w S)).dark (recordsIn w r S)
  have e := Signed.mono (recorded w r S) (none,j0) dark (List.replicate h a)
    (n:=h) (by simp) (fun p m => by rw [(List.mem_replicate.mp m).2];exact good _)
  have q : ∑ x,a x=1 := by
    unfold a vertexLaw table
    rw [Signed.tagSum none j0 v tot,Signed.total (none : Report (entire w)) (model (entire w) 1033) (modelMass (entire w) 1033)]
  refine (e (empty_subset U)).trans ?_
  rw [Signed.emptyRate,List.map_replicate]
  simp [q]

namespace Center
variable {X N T : Type} [Fintype N] [DecidableEq N] [Fintype T] {p : X → Path}

theorem allUnit (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (S : T → Finset Probe) (short : ∀ t,(S t).card≤37)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J) (C : ∀ t,N → Row p (target t))
    (mass : ∑ t,m t*(∏ i,(C t i).M) ≤ 1)
    (U : T → (N → Word) → Finset Probe) (h : ℕ) :
    atRate radius (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t)) (U t b) i) h ≤ 1 := by
  let e := List.replicate h ((1:ℚ)-2048*radius,2048*radius)
  have a := mixSum (T:=T × (N → Word)) e (fun z => m z.1 * total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (ranks z.1) (S z.1)) (U z.1 z.2)) 0
  simp only [Fintype.sum_prod_type] at a
  change Signed.mix e _ _ ≤ _
  rw [←a]
  apply le_trans _ mass
  apply sum_le_sum
  intro t _
  refine le_trans (b:=∑ _ : N → Word,m t * total (C t)) ?_ ?_
  · apply sum_le_sum
    intro u _
    exact (mul_le_mul_of_nonneg_left
      (unitRate j0 v tot low (target t) (ranks t) (S t) (U t u) (short t) h)
      (mul_nonneg (pos t) (totalLow _))).trans_eq (mul_one _)
  have wc : Fintype.card Word = 256 := by simp [Word]
  rw [sum_const,card_univ,Fintype.card_fun,wc,nsmul_eq_mul,total,prod_div_distrib,
    prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

#print axioms allUnit
end Center
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
