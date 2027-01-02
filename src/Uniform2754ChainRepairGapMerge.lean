import Uniform2754ChainRepairGapSource
import Uniform2754ChainRepairOuterLayout
import Uniform2754ChainRepairGapLayout
import Uniform2754ChainRepairGapSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {j : ℕ} {I J X : Type} [DecidableEq X]
    (S : Finset I) (L : I → Instance n j) (H : Finset J)
    (v : J → Fin n → ℚ) (m : J → ℚ) (link : I → J)

def rawWeight (xs : Demand n) :=
  ∑ i∈S.filter (fun t => (L t).listed=xs),(L i).mult*(L i).d.prior

structure Prefix where
  sent : ∀ i∈S,link i∈H
  unique : Set.InjOn (fun t => (link t,(L t).listed)) (S : Set I)
  nn : ∀ i∈H,0 ≤ m i
  lo : ∀ i∈H,∀ a,1/2048 ≤ v i a
  rates : I → Fin n → ℚ
  source : ∀ i∈S,(L i).d.Source (rates i)
  priced : ∀ i∈S,(L i).mult * (probability (L i).d.target *
      probability (history (L i).d.A)*2) ≤ m (link i)
  scaled : ∀ i∈S,∀ a,Plan.adjustedRate (L i).key j (rates i) a ≤ v (link i) a

variable {S L H v m link}
variable [DecidableEq J]

theorem Prefix.pay (e : Prefix S L H v m link) (xs : Demand n) :
    rawWeight S L xs ≤ ∑ i∈H,m i * (∏ a∈owners xs,v i a) * returnPrice xs := by
  let T := S.filter (fun t => (L t).listed=xs)
  have h : T.image link ⊆ H := by
    intro i u
    obtain ⟨t,g,rfl⟩ := mem_image.mp u
    exact e.sent t (mem_filter.mp g).1
  have inj : Set.InjOn link (T:Set I) := by
    intro a ha b hb u
    obtain ⟨ma,xa⟩ := mem_filter.mp ha
    obtain ⟨mb,xb⟩ := mem_filter.mp hb
    exact e.unique ma mb (Prod.ext u (xa.trans xb.symm))
  have rnn (ys : Demand n) : 0 ≤ returnPrice ys := by rw [bitsPrice];positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun i g _ =>
    mul_nonneg (mul_nonneg (e.nn i g) (prod_nonneg fun a _ =>
      le_trans (by norm_num) (e.lo i g a))) (rnn xs)))
  rw [sum_image inj]
  refine sum_le_sum fun t u => ?_
  obtain ⟨g,eq⟩ := mem_filter.mp u
  rw [←eq]
  have src := e.source t g
  refine (mul_le_mul_of_nonneg_left ((L t).d.fixedPrior _ src) (L t).nn).trans ?_
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rnn _)
  refine mul_le_mul (e.priced t g) (prod_le_prod ?_ (fun a _ => e.scaled t g a))
    (prod_nonneg ?_) (e.nn _ (e.sent t g))
  all_goals
    intro a _
    have := src.positive a
    have hn : 1 ≤ degreeScale (L t).key.val (j+1) := le_max_left ..
    unfold Plan.adjustedRate
    positivity

theorem Prefix.pooled (e : Prefix S L H v m link)
    {s : Finset X} {A o : ℚ}
    (l : RawGroups.Layout ((S.image (fun t => (L t).listed)).image code) s o)
    (ho : 0 ≤ o) (ha : 0 ≤ A)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ A*o^b) (a : Shape) :
    budget S L a (A*∏ x∈s,(l.aliasFee x+l.newFee x)) o := by
  intro b _
  refine le_trans (le_of_eq ?_) (RawGroups.layout _ (rawWeight S L) H v m e.nn e.lo
    (fun xs _ => e.pay xs) l ho ha roll b)
  unfold RawGroups.sumTerms rawWeight
  rw [←sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht :
    ∀ t∈S,(L t).listed∈S.image (fun i => (L i).listed))]
  refine sum_congr rfl fun xs _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun t h => congrArg (fun ys => (L t).mult*(L t).d.prior * SheetMass.freshCount (unused ys).card b) (mem_filter.mp h).2
end Grouped
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def markers (a : Shape) (o : ℚ) :=
  ∏ z∈a.marks.toFinset,(GapEdges.aliasFee z+o*GapEdges.edge z)

theorem Prefix.pieces (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) {A o : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ A*o^b) :
    budget S L a (A*markers a o) o := by
  let D := S.image (fun t => (L t).listed)
  have good : ∀ ys∈D,Regular ys := by
    intro ys u
    obtain ⟨t,_,rfl⟩ := mem_image.mp u
    exact GapEdges.plan (L t).d
  have share : ∀ ys∈D,ys.map forget=a.marks := by
    intro ys u
    obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact (same _ ht).2.2.2
  exact e.pooled (GapEdges.layout D a.marks good share o ho) ho ha roll a

theorem Prefix.bound (e : Prefix S L H v m link) {a : Shape}
    (same : agrees S L a) {A o c x : ℚ} (ha : 0 ≤ A) (ho : 0 ≤ o)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ A*o^b)
    (hc : 1 ≤ c) (hx : 0 ≤ x) (Z : Scale) (b : ℕ) (nz : 0<x^b) :
    inputs S L c Z b ≤ (A*markers a o)*(upper a c o x (read Z b)/x^b) := by
  refine transform S L same hc ho (mul_nonneg ha ?_) hx Z b nz (e.pieces same ha ho roll)
  exact prod_nonneg fun z _ => add_nonneg (GapEdges.aliasNN z) (mul_nonneg ho
    (le_trans (by norm_num) (GapEdges.edgePos z)))
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
