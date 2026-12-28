import Uniform2754ChainThreeSuffixBound

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **SuffixBound**, the first-step interface for
named B labels (audit item (3b); the referee note on `Uniform2754ChainThreeSuffixBound`). The
admission `m − e ≥ ℓ` is `NamedLink`'s count of named B labels. It is the test `m-e >= named`
that `roll(exe, H, b, T, named)` in `docs/reduction/scripts/three_grid_roll.py` applies at the
cut date only (`tables`). At the first roll after a cut with `ℓ` named B
labels, only strips with `ℓ ≤ marks − early` occur (`Named ℓ t`). `cutTable` keeps only the
menu blocks that pass the same test.

* `SuppliesNamed ℓ`: `Supplies` restricted to sets of live strips that are all `Named ℓ`.
* `namedSupplies`: `Supplies Φ` gives `SuppliesNamed ℓ (Supply.named ℓ Φ)`. The named rows keep
  every row of a passing shape (`rowMassFilter`), and a failing shape has no named strips.
* `rnamedAccepts`, `rnamedOf`, `rcoverNamed`, `rcombinedNamed`: `raccepts`, `racceptsOf`,
  `rcoverLanes`, `rcombined` with every strip `Named ℓ`. The proofs are the same.
* `firstStepNamed`: from `Supplies Φ`, named live strips at their revised cost, weighted by any
  good table, are paid by `rroll (namedStep ℓ (Φ.step d))`. With `namedCovers` this is the
  interface. `cutStep`: the same against `cutTable L ℓ c` when `L c = Φ.step d`.

Hypotheses: `Supplies Φ` (the physical part, as in `racceptsOf`), and `Named ℓ` on the strips of
`V`. The second is satisfiable: `ℓ = 0` holds for every strip, and then `firstStepNamed` is
`rcombined (racceptsOf sup ...)`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Coins.Account.SuffixNamed
open Rolling SuffixBound Colors Wide.Repair.Hybrid
variable {n s g q f : ℕ} {M : Policies} {z : Lanes n}

/-- The admission for `ℓ` named B labels. -/
def Named (ℓ : ℕ) (t : Colors.Strip) : Prop := ℓ ≤ t.block.marks - t.block.early

open CarrierAccept in
/-- `Supplies`, for sets of live strips that are all named. -/
def SuppliesNamed {n : ℕ} (ℓ g q f d : ℕ) (M : Policies) (Φ : CarrierAccept.Supply) : Prop :=
  ∀ z : Lanes n, ∀ p : Census, ∀ U : Finset Colors.Strip,
    (∀ t∈U, (∃ y : Anonymous, y.live g q f d M z ∧ y.P=p ∧ y.strip=t) ∧ Named ℓ t) → U.Nonempty →
    p∈Φ.source ∧ ∀ σ : CarrierAccept.Shape,
      (∑ t∈U.filter (fun t => shapeOf t.block=σ), massOf t.block) ≤ rowMass (Φ.rows p) σ

open CarrierAccept in
theorem rowMassFilter (P : CarrierAccept.Shape → Prop) [DecidablePred P] (rs : List (CarrierAccept.Shape × ℚ))
    (σ : CarrierAccept.Shape) :
    rowMass (rs.filter fun r => decide (P r.1)) σ = if P σ then rowMass rs σ else 0 := by
  induction rs with
  | nil => simp [rowMass]
  | cons r rs ih =>
    by_cases h : P r.1
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [rowMass,ih]
      by_cases e : r.1 = σ
      · rw [e] at h; simp [e,h]
      · simp [e]
    · rw [List.filter_cons_of_neg (by simpa using h),ih]
      by_cases e : r.1 = σ
      · rw [e] at h; simp [h]
      · simp [rowMass,e]

open CarrierAccept in
/-- The named supply rows supply the named strips. -/
theorem namedSupplies {ℓ d : ℕ} {Φ : CarrierAccept.Supply} (sup : Supplies (n:=n) g q f d M Φ) :
    SuppliesNamed (n:=n) ℓ g q f d M (Supply.named ℓ Φ) := by
  intro z p U h ne
  obtain ⟨mem,bound⟩ := sup z p U (fun t ht => (h t ht).1) ne
  refine ⟨mem,fun σ => ?_⟩
  have e := rowMassFilter (fun σ : CarrierAccept.Shape => ℓ ≤ σ.2.2.2.1 - σ.2.2.2.2.1) (Φ.rows p) σ
  change _ ≤ rowMass ((Φ.rows p).filter fun r => decide (ℓ ≤ r.1.2.2.2.1 - r.1.2.2.2.2.1)) σ
  rw [e]
  split_ifs with c
  · exact bound σ
  · refine le_of_eq (sum_eq_zero fun t ht => absurd ?_ c)
    rw [← (mem_filter.mp ht).2]
    exact (h t (mem_filter.mp ht).1).2

/-- `raccepts`, for sets of live strips that are all named. -/
def rnamedAccepts {n : ℕ} (ℓ g q f s : ℕ) (M : Policies) (S : Rolling.Step) :=
  ∀ z : Lanes n, ∀ p : Census, ∀ U : Finset Colors.Strip,
    (∀ t∈U, (∃ y : Anonymous, y.live g q f s M z ∧ y.P=p ∧ y.strip=t) ∧ Named ℓ t) →
    U.Nonempty → p ∈ S.source ∧
      (∑ t∈U, rlane (decide (s=32)) t.block p (census z)) ≤ rentry S p (census z)

open CarrierAccept in
/-- `racceptsOf` for named strips: the named supply and its cover give `rnamedAccepts`. -/
theorem rnamedOf {ℓ d : ℕ} {Φ : CarrierAccept.Supply} {S : Rolling.Step}
    (sup : SuppliesNamed (n:=n) ℓ g q f d M Φ) (c : CarrierAccept.covers d Φ S) :
    rnamedAccepts (n:=n) ℓ g q f d M S := by
  intro z p U live ne
  obtain ⟨mem,bound⟩ := sup z p U live ne
  have pS : p∈S.source := c.2.1 p mem
  refine ⟨pS,?_⟩
  let A := U.image fun t : Colors.Strip => shapeOf t.block
  have unitNN (σ) (hσ : σ∈A) : 0 ≤ rlane (decide (d=32)) (unitOf σ) p (census z) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hσ
    obtain ⟨⟨y,hy,-,rfl⟩,-⟩ := live t ht
    have v := (part_eq hy).1
    exact rlaneNN _ (w:=unitOf (shapeOf y.strip.block))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _
  have massNN : ∀ w∈S.menu p, 0 ≤ massOf w := fun w m =>
    mul_nonneg (S.valid p pS w m).2.2.2.1 (S.valid p pS w m).2.2.2.2
  have rowLe (σ : CarrierAccept.Shape) : rowMass (Φ.rows p) σ ≤ menuMass (S.menu p) σ := by
    by_cases h : ∃ r∈Φ.rows p, r.1=σ
    · obtain ⟨r,hr,rfl⟩ := h
      exact c.2.2 p mem r hr
    · push Not at h
      rw [rowMassZero h]
      exact menuMassNN massNN σ
  have entryEq : rentry S p (census z) =
      ((S.menu p).map fun w => rlane (decide (d=32)) w p (census z)).sum := by
    rw [rentry,c.1]
  calc (∑ t∈U, rlane (decide (d=32)) t.block p (census z))
      = ∑ σ∈A, ∑ t∈U.filter (fun t => shapeOf t.block=σ),
          rlane (decide (d=32)) t.block p (census z) :=
        (sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _).symm
    _ = ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) *
          ∑ t∈U.filter (fun t => shapeOf t.block=σ), massOf t.block := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [rlaneScale,(mem_filter.mp ht).2,mul_comm]
    _ ≤ ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) * rowMass (Φ.rows p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (bound σ) (unitNN σ hσ)
    _ ≤ ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) * menuMass (S.menu p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (rowLe σ) (unitNN σ hσ)
    _ = (((S.menu p).filter fun w => decide (shapeOf w∈A)).map
          fun w => rlane (decide (d=32)) w p (census z)).sum :=
        rmenuSplit _ _ _ A _
    _ ≤ rentry S p (census z) := by
        rw [entryEq]
        refine ((List.filter_sublist).map _).sum_le_sum ?_
        intro x hx
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        exact rlaneNN _ (S.valid p pS w hw) _ _

theorem rcoverNamed {ℓ : ℕ} {V : Finset Anonymous} {p : Census} {S : Rolling.Step}
    (live : ∀ y∈V, y.live g q f s M z ∧ Named ℓ y.strip) (same : ∀ y∈V, y.P=p)
    (nonempty : V.Nonempty) (h : rnamedAccepts (n:=n) ℓ g q f s M S) :
    p ∈ S.source ∧ (∑ y∈V, rcost s y) ≤ rentry S p (census z) := by
  let W := V.image Anonymous.strip
  have act (t) (ht : t∈W) :
      (∃ y : Anonymous, y.live g q f s M z ∧ y.P=p ∧ y.strip=t) ∧ Named ℓ t := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact ⟨⟨y,(live _ hy).1,same _ hy,rfl⟩,(live _ hy).2⟩
  obtain ⟨mem,price⟩ := h z p W act (nonempty.image _)
  refine ⟨mem,le_trans ?_ price⟩
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V, y.strip∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro t ht
  obtain ⟨y,hy,e⟩ := mem_image.mp ht
  exact rlaneSum (fun _ m => (live _ (mem_filter.mp m).1).1)
    (fun _ m => ⟨(mem_filter.mp m).2,same _ (mem_filter.mp m).1⟩) ⟨y,mem_filter.mpr ⟨hy,e⟩⟩

/-- `rcombined` for named strips. -/
theorem rcombinedNamed {ℓ : ℕ} {V : Finset Anonymous} {S : Rolling.Step} {T : Table}
    (live : ∀ y∈V, y.live g q f s M z ∧ Named ℓ y.strip)
    (h : rnamedAccepts (n:=n) ℓ g q f s M S) (nn : good T) :
    (∑ y∈V, rcost s y * T y.P) ≤ rroll S T (census z) := by
  let W := V.image Anonymous.P
  have bill (p) (hp : p∈W) :
      p∈S.source ∧ (∑ y∈V.filter (fun y => y.P=p), rcost s y) ≤ rentry S p (census z) := by
    obtain ⟨y,hy,e⟩ := mem_image.mp hp
    exact rcoverNamed (fun _ m => live _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
      ⟨y,mem_filter.mpr ⟨hy,e⟩⟩ h
  have sub : W⊆S.source := fun _ m => (bill _ m).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun p => T p * rentry S p (census z))
    sub (fun p hp _ => mul_nonneg (nn _) (rentryNN S hp _)))
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V, y.P∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill p hp).2 (nn _))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2,mul_comm])

open CarrierAccept in
/-- The first step after a cut with `ℓ` named B labels. -/
theorem firstStepNamed {ℓ d : ℕ} {Φ : CarrierAccept.Supply} {V : Finset Anonymous} {T : Table}
    (sup : Supplies (n:=n) g q f d M Φ)
    (live : ∀ y∈V, y.live g q f d M z ∧ Named ℓ y.strip) (nn : good T) :
    (∑ y∈V, rcost d y * T y.P) ≤ rroll (namedStep ℓ (Φ.step d)) T (census z) :=
  rcombinedNamed live (rnamedOf (namedSupplies sup) (namedCovers ℓ Φ d)) nn

open CarrierAccept in
/-- The same against the cut table, when the step at the cut is the canonical one. -/
theorem cutStep {ℓ d c : ℕ} {Φ : CarrierAccept.Supply} {V : Finset Anonymous} {L : ℕ → Rolling.Step}
    (sup : Supplies (n:=n) g q f d M Φ) (hL : L c = Φ.step d)
    (live : ∀ y∈V, y.live g q f d M z ∧ Named ℓ y.strip) :
    (∑ y∈V, rcost d y * rrolled L (c+4) y.P) ≤ cutTable L ℓ c (census z) := by
  rw [cutTable,hL]
  exact firstStepNamed sup live (rrolledGood L _)

end Coins.Account.SuffixNamed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.SuffixNamed.rowMassFilter
#print axioms Coins.Account.SuffixNamed.namedSupplies
#print axioms Coins.Account.SuffixNamed.rnamedOf
#print axioms Coins.Account.SuffixNamed.rcoverNamed
#print axioms Coins.Account.SuffixNamed.rcombinedNamed
#print axioms Coins.Account.SuffixNamed.firstStepNamed
#print axioms Coins.Account.SuffixNamed.cutStep
