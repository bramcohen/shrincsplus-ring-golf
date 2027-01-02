import SignLogInstalledGridFree2752

/-! Physical input via counts of raw tables, ordinary words and coin indices. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf Finset OracleComp
open _root_.Alias29.U2752
open _root_.Alias29.Contest (footprint)
open _root_.Alias29.U2754.Images (request gather gather_bij select RawTable install
  read_installed untouched unpackCoefficients fieldCount)
open Short2755.Primary.RootGame.Counter92 (represented)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins TS)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

private theorem pushDiv {X : Type} (s : Finset X) (g : X → ℚ) (d : ℚ) :
    (∑ x ∈ s, g x) / d = ∑ x ∈ s, g x / d := by
  simp only [div_eq_mul_inv, sum_mul]

variable {Ω A L Z I : Type} [DecidableEq L] [Fintype Ω] [Fintype A] [Fintype Z] [Fintype I]

def atomMass (layout : A → L) (fields : ℕ) (wt : I → ℚ) (x : A × Z × I) : ℚ :=
  wt x.2.2 / Fintype.card Z /
    (univ.filter (fun r => layout r = layout x.1)).card / fields

theorem atom_mean [DecidableEq (A × Z × I)] (layout : A → L) (fields : ℕ) (wt : I → ℚ) (index : Ω → A × Z × I)
    (count : ∀ x, ((univ.filter fun w => index w = x).card : ℚ) / Fintype.card Ω =
      atomMass layout fields wt x)
    (f : A → Z → I → ℚ) :
    (𝔼 w, f (index w).1 (index w).2.1 (index w).2.2) =
      (∑ l ∈ univ.image layout, 𝔼 r ∈ univ.filter (fun r => layout r = l),
        𝔼 z, ∑ i, wt i * f r z i) / fields := by
  let g := fun x : A × Z × I => f x.1 x.2.1 x.2.2
  trans ∑ x, atomMass layout fields wt x * g x
  · change (𝔼 w, g (index w)) = _
    rw [Fintype.expect_eq_sum_div_card, ← sum_fiberwise _ index, pushDiv]
    refine sum_congr rfl fun x _ => ?_
    rw [← count]
    have h : (∑ w with index w = x, g (index w)) =
        ∑ _w ∈ univ.filter (fun w => index w = x), g x :=
      sum_congr rfl fun w hw => congrArg g (mem_filter.mp hw).2
    rw [h, sum_const, nsmul_eq_mul]
    ring
  · rw [Fintype.sum_prod_type]
    have h : ∀ r ∈ univ, layout r ∈ univ.image layout := fun r hr => mem_image_of_mem layout hr
    rw [← sum_fiberwise_of_maps_to h, pushDiv]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.expect_eq_sum_div_card, pushDiv, pushDiv]
    refine sum_congr rfl fun r hr => ?_
    rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, pushDiv, pushDiv, pushDiv]
    refine sum_congr rfl fun z _ => ?_
    rw [pushDiv, pushDiv, pushDiv]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [atomMass, g]
    rw [(mem_filter.mp hr).2]
    ring

variable {K V : Type} {N : ℕ} {D : Finset Query} (B : Draw Ω K V N D)
  (a : Adversary SignerLog.sub.sizes)
  (σ : SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)
  (i j : Half)

abbrev coinSample := Classical.choice (represented (TS (tapeSize a)))

/-- Counts refer to the entire population, including fallback points.
The assignment includes overwritten coordinates with multiplicity. -/
structure Physical where
  index : Ω → RawTable × Tables D × (coinSample a).I
  count : ∀ x, ((univ.filter fun w => index w = x).card : ℚ) / Fintype.card Ω =
    atomMass unpackCoefficients fieldCount (coinSample a).law.wt x
  raw : ∀ w, gather (B.before w i j ∘ select (σ (key i j)) D (sites (key i j))) =
    (index w).1
  ordinary : ∀ w (e : D), (∀ b, request (σ (key i j)) b ≠ e.val) →
    B.before w i j e = (index w).2.1 e
  privateCoin : ∀ w, B.coins w = (coinSample a).out (index w).2.2

theorem Draw.physical (P : Physical B a σ sites i j) (F : Tables D → Coins → ℚ) :
    univ.expect (fun w => F (B.before w i j) (B.coins w)) =
      lawAt D σ sites (key i j) (fun y => coinMean a (F y)) := by
  let put := install (σ (key i j)) D (sites (key i j))
  have filled (w : Ω) : B.before w i j = put (P.index w).1 (P.index w).2.1 := by
    have h := gather_bij.1 ((P.raw w).trans
      (read_installed (σ (key i j)) D (sites (key i j)) (P.index w).1 (P.index w).2.1).symm)
    funext e
    by_cases hit : ∃ b, request (σ (key i j)) b = e.val
    · obtain ⟨b,hb⟩ := hit
      have he : select (σ (key i j)) D (sites (key i j)) b = e := Subtype.ext hb
      rw [← he]
      exact congrFun h b
    · have no := not_exists.mp hit
      exact (P.ordinary w e no).trans (untouched _ _ (sites (key i j)) _ _ e no).symm
  refine Eq.trans ?_ (atom_mean unpackCoefficients fieldCount (coinSample a).law.wt P.index
    P.count (fun r z c => F (put r z) ((coinSample a).out c)))
  apply congrArg (fun g : Ω → ℚ => univ.expect g)
  funext w
  rw [filled w, P.privateCoin w]

theorem Draw.physical_transfer [Nonempty Ω] (Q : ℕ)
    (P : ∀ i j, Physical B a σ sites i j) (C : ∀ i j, B.freeData i j)
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) :=
  B.transfer a Q σ sites (fun i j => B.physical a σ sites i j (P i j))
    (fun i j => B.free i j (C i j)) domain complete covers

#print axioms Draw.physical_transfer
#print axioms atom_mean
#print axioms Draw.physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
