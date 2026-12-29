import Uniform2754ChainThreeNamedRevisedStep
import Uniform2754ChainThreeSuffixNamed
import Uniform2754ChainThreeNamedLink

/-!
New module (no old counterpart). R5 of the revised named chain: the named cut on the first step
of the revised sweep (`docs/reduction/ThreeQuiet2752.md`; `docs/reduction/ThreeGridChanges.md` §6;
the three-grid brief **SuffixBound**, cut tables). These are cost accounting lemmas for the
revised credit chain. This is a partial-block quote. It is not the full `tripleRows` bound.

At the opening date `s`, a first leg whose block has `ℓ ≤ marks − early` (`Admits`) is paid by
the cut table `cutTable L ℓ s`, which keeps only the menu blocks that pass the same test. Later
dates use the ordinary revised step of R4.

* `binsOn`, `legsOn`: `rnoLabels` and `rcontracted` at one date, for legs, bins and strips whose
  block satisfies a test `Q`. The block passes unchanged from leg (`groupOf`) to bin, chart and
  anonymous strip, and `Strip.block` keeps `marks` and `early`.
* `Admits ℓ g s u`: the admission `ℓ ≤ m − e` on the block of the leg's bin.
* `cutFirst`: from `Supplies Φ` at `s` with `L s = Φ.step s`, admitted legs from lane `a`,
  priced against `rescale (rrolled L)` at `s+4`, are paid by
  `scale (census a) · cutTable L (ℓ a) s (census a)` (`SuffixNamed.cutStep`).
* `admitsZero`, `cutZeroFirst`: with `ℓ = 0` every leg is admitted and the cut table is
  `rrolled L s` (`cutZero`). This is the case `remaining j ≠ 0` of ThreeQuiet2752.
* `rsweepCut`: `rsweep` whose first step is asked only of admitted first legs, with first value
  `G` and the rest by `rrecurring`.
* `Named.revaluateCut`: `Named.revaluate` with `rsweepCut`, under the hypothesis that every
  tagged route's first leg is admitted from its start lane.
* `namedCount`, `legAdmitted`, `headAdmit`: on a feasible calendar every leg at `s`, so the first leg of `blocksOf` is admitted with
  `ℓ = namedCount Nm (source)`, the named labels in lane `B` at `s`, when no named path is `near`
  the goal at `s+4` (`NamedLink.legsHonest`, `NamedLink.legAdmit`). This `near` premise is
  `Named.Quiet (s+4)`, which ThreeQuiet2752 proves only for `remaining j = 0`.

Hypotheses. `cutFirst` needs `s ≤ 28 ∨ s = 32` (for `binCharge`), `Supplies` and the step
identity. `revaluateCut` needs the first-leg admission on the tagged routes. `headAdmit` needs
the carrier premises of `restore` and the `near` premise. They are jointly satisfiable: with
`Nm = ∅` (or `ℓ = 0`) admission holds for every leg (`admitsZero`) and `cutFirst` is the R4 step.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false
variable {n B s : ℕ}

namespace Coins.Account.Colors
open Rolling SuffixBound Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies}

/-- `rnoLabels` at one date, for bins and strips whose block passes `Q`. -/
theorem binsOn {T : ℕ → Table} (nn : ∀ d,good (T d)) (Q : Rolling.Block → Prop)
    (z : Lanes n) (C : ℚ)
    (fees : ∀ W : Finset Anonymous,(∀ y∈W,y.live g q f s M z ∧ Q y.strip.w) →
      (∑ y∈W,rcost s y * T (s+4) y.P) ≤ C)
    (U : Finset (Bin n)) (live : ∀ b∈U,b.available g q f s M z ∧ Q (b.Y.stat g s b.M)) :
    (∑ b∈U,b.normalized g s * ReturnCharge.gain g s b * T (s+4) b.P) ≤
      (scale (census z):ℚ) * C := by
  let V := U.image (chart g s)
  let W := V.image (anon z)
  have vr (x) (hx : x∈V) : x.real g q f s M z ∧ Q x.w := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨⟨b,(live _ hb).1,rfl⟩,(live _ hb).2⟩
  have wr (y) (hy : y∈W) : y.live g q f s M z ∧ Q y.strip.w := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨⟨x,(vr _ hx).1,rfl⟩,(vr _ hx).2⟩
  let Q' := T (s+4)
  calc
    _ ≤ (scale (census z):ℚ) * (∑ x∈V,yGain s (anon z x) *
          (x.cost s*Q' x.P / (census z).a.choose x.w.fresh)) := by
      rw [mul_sum,←sum_fiberwise_of_maps_to (show ∀ b∈U,chart g s b∈V from
        fun b hb => mem_image_of_mem _ hb)]
      apply sum_le_sum
      intro x hx
      obtain ⟨b,hb,e⟩ := mem_image.mp hx
      have fib : ∀ c∈U.filter (fun c => chart g s c = x),
          c.normalized g s * ReturnCharge.gain g s c * Q' c.P =
            yGain s (anon z x) * (c.normalized g s * Q' c.P) := by
        intro c hc
        rw [gainEq g s c z,(mem_filter.mp hc).2]
        ring
      rw [sum_congr rfl fib,←mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (chartMass (fun _ m => (live _ (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)
          ⟨b,mem_filter.mpr ⟨hb,e⟩⟩ Q' (nn _)) (yGainNN s _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (fees W wr)
      rw [←sum_fiberwise_of_maps_to (show ∀ x∈V,anon z x∈W from fun x hx => mem_image_of_mem _ hx)]
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,e⟩ := mem_image.mp hy
      have fib : ∀ x'∈V.filter (fun x' => anon z x' = y),
          yGain s (anon z x') * (x'.cost s*Q' x'.P / (census z).a.choose x'.w.fresh) =
            yGain s y * (x'.cost s*Q' x'.P / (census z).a.choose x'.w.fresh) := by
        intro x' hx'
        rw [(mem_filter.mp hx').2]
      rw [sum_congr rfl fib,←mul_sum]
      unfold rcost
      rw [mul_comm (y.cost s) (yGain s y),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (stripMass (fun _ m => (vr _ (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)
          ⟨x,mem_filter.mpr ⟨hx,e⟩⟩ Q' (nn _)) (yGainNN s y)

/-- `rcontracted` at one date, for legs whose bin block passes `Q`. -/
theorem legsOn {T : ℕ → Table} (nn : ∀ d,good (T d)) (ds : s ≤ 28 ∨ s = 32)
    (Q : Rolling.Block → Prop) (z : Lanes n) (C : ℚ)
    (fees : ∀ W : Finset Anonymous,(∀ y∈W,y.live g q f s M z ∧ Q y.strip.w) →
      (∑ y∈W,rcost s y * T (s+4) y.P) ≤ C)
    (U : Finset (Leg n))
    (use : ∀ u∈U,u.source g s = z ∧ u.valid g q f s M ∧
      Q ((groupOf g s u).Y.stat g s (groupOf g s u).M)) :
    (∑ u∈U,ReturnCharge.revised g s u * rescale T (s+4) u.next) ≤ (scale (census z):ℚ) * C := by
  let W := U.image (groupOf g s)
  have good (b) (hb : b∈W) : b.available g q f s M z ∧ Q (b.Y.stat g s b.M) := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp hb
    exact ⟨⟨u,(use u h).1,(use u h).2.1,rfl⟩,(use u h).2.2⟩
  refine le_trans ?_ (binsOn nn Q z C fees W good)
  rw [←sum_fiberwise_of_maps_to (show ∀ u∈U,groupOf g s u∈W from
    fun u hu => mem_image_of_mem _ hu)]
  apply sum_le_sum
  intro b hb
  obtain ⟨u,hu,e⟩ := mem_image.mp hb
  exact ReturnCharge.binCharge ds (T (s+4)) (nn _) (fun _ m => (mem_filter.mp m).2)
    (fun _ m => (use _ (mem_filter.mp m).1).1)
    (fun _ m => (use _ (mem_filter.mp m).1).2.1.2.2.2.1) ⟨u,mem_filter.mpr ⟨hu,e⟩⟩

/-- The admission `ℓ ≤ m − e` on the block of a leg's bin. -/
def Admits (ℓ g s : ℕ) (u : Leg n) : Prop :=
  ℓ ≤ ((groupOf g s u).Y.stat g s (groupOf g s u).M).marks -
    ((groupOf g s u).Y.stat g s (groupOf g s u).M).early

theorem admitsZero (g s : ℕ) (u : Leg n) : Admits 0 g s u := Nat.zero_le _

open CarrierAccept in
/-- **cutFirst**: admitted first legs are paid by the cut table. -/
theorem cutFirst {L : ℕ → Rolling.Step} {Φ : CarrierAccept.Supply} (ds : s ≤ 28 ∨ s = 32)
    (sup : Supplies (n:=n) g q f s M Φ) (hL : L s = Φ.step s) (ℓ : Lanes n → ℕ)
    (a : Lanes n) (U : Finset (Leg n))
    (use : ∀ u∈U,u.source g s = a ∧ u.valid g q f s M ∧ Admits (ℓ a) g s u) :
    (∑ u∈U,ReturnCharge.revised g s u * rescale (rrolled L) (s+4) u.next) ≤
      (scale (census a):ℚ) * cutTable L (ℓ a) s (census a) :=
  legsOn (rrolledGood L) ds (fun w => ℓ a ≤ w.marks - w.early) a _
    (fun _ live => SuffixNamed.cutStep sup hL (fun y hy => ⟨(live y hy).1,(live y hy).2⟩)) U use

/-- With `ℓ = 0` the cut value is the R4 value `rescale (rrolled L) s`. -/
theorem cutZeroFirst (L : ℕ → Rolling.Step) (hs : s < 36) (a : Lanes n) :
    (scale (census a):ℚ) * cutTable L 0 s (census a) = rescale (rrolled L) s a := by
  rw [cutZero L hs]
  rfl

end Coins.Account.Colors

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {ds : List ℕ} {g q f : ℕ} {M : Policies}

/-- `rsweep` whose first step is asked only of admitted first legs. -/
theorem rsweepCut {I : Type} (z : I → Lanes n) (B : I → ℚ)
    {F : ℕ → Lanes n → ℚ} {G : Lanes n → ℚ} {Adm : Lanes n → Leg n → Prop}
    (base : ∀ l,0 ≤ F 36 l) (atEnd : ∀ i,B i ≤ F 36 (z i))
    (dates : calendar s (s::ds))
    (first : ∀ a : Lanes n,∀ U : Finset (Leg n),
      (∀ u∈U,u.source g s = a ∧ u.valid g q f s M ∧ Adm a u) →
        (∑ u∈U,ReturnCharge.revised g s u * F (s+4) u.next) ≤ G a)
    (step : rrecurring g q f M F ds)
    (a : Lanes n) (paths : I → List (Leg n)) (S : Finset I)
    (ok : ∀ i∈S,chainOK g q f M (z i) (s::ds) (paths i) a)
    (adm : ∀ i∈S,Adm a ((paths i).headD (blankLeg n)))
    (inj : ∀ i∈S,∀ j∈S,z i=z j → paths i=paths j → i=j) :
    ∑ i∈S,rchainCost g (s::ds) (paths i)*B i ≤ G a := by
  obtain ⟨_,_,tail⟩ := dates
  let head := fun i => (paths i).headD (blankLeg n)
  let U := S.image head
  have parts (i) (hi : i∈S) :
      paths i=head i::(paths i).tail ∧ (head i).source g s=a ∧
        (head i).valid g q f s M ∧ chainOK g q f M (z i) ds (paths i).tail (head i).next := by
    have h := ok i hi
    unfold head
    cases k : paths i with
    | nil => simp [k,chainOK] at h
    | cons y ys => rw [k] at h;exact ⟨rfl,h⟩
  have valid (u) (hu : u∈U) : u.source g s=a ∧ u.valid g q f s M ∧ Adm a u := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp hu
    exact ⟨(parts i m).2.1,(parts i m).2.2.1,adm i m⟩
  refine le_trans ?_ (first a U valid)
  rw [←sum_fiberwise_of_maps_to (show ∀ i∈S,head i∈U from fun i hi => mem_image_of_mem head hi)]
  apply sum_le_sum
  intro u hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rsweep z B base atEnd tail step u.next
    (fun i => (paths i).tail) (S.filter (fun i => head i=u)) ?_ ?_) (revisedNN ..))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro i hi
    obtain ⟨m,j⟩ := mem_filter.mp hi
    conv_lhs => rw [(parts i m).1,rchainCost,j,mul_assoc]
  · intro i hi
    obtain ⟨m,j⟩ := mem_filter.mp hi
    rw [←j];exact (parts i m).2.2.2
  intro i hi j hj r eq
  obtain ⟨mi,ei⟩ := mem_filter.mp hi
  obtain ⟨mj,ej⟩ := mem_filter.mp hj
  apply inj i mi j mj r
  exact (parts i mi).1.trans ((congrArg₂ List.cons (ei.trans ej.symm) eq).trans (parts j mj).1.symm)

/-- The named labels in lane `B` of a start lane. -/
def namedCount (Nm : Finset (Fin n)) (a : Lanes n) : ℕ := (Nm.filter fun i => a i = .b).card

variable {a : Fin n → Contacts.Path} {w : Contacts.Path} {r v : ℕ} {us : Atlas (Fin n)}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {z : Lanes n} {X : Tracks n}

/-- Every leg of `blocksOf` at the opening date `s` on a feasible calendar is admitted for the
named labels in lane `B`, when no named path is `near` the goal at `s+4`. -/
theorem legAdmitted (u : Leg n) (dates : calendar s (s::ds)) (hs : s ≠ 32)
    (e : Wide.Repair.Hybrid.possible p r q v a w R (s::ds) us)
    (physical : ∀ i b,Models (a i) w b (X i b))
    (fin : ∀ i,(z i).honest (a i) w 36)
    (mem : (s,u) ∈ (s::ds).zip (blocksOf r (Wide.Repair.missing a w R) X z (s::ds) us))
    (Nm : Finset (Fin n)) (far : ∀ i∈Nm,¬ near (a i) w (s+4)) :
    Colors.Admits (namedCount Nm (u.source r s)) r s u := by
  have honest := NamedLink.legsHonest dates e physical fin s u mem
  have h := NamedLink.legAdmit u (Colors.groupOf r s u).M hs honest
    (Nm.filter fun i => u.source r s i = .b)
    (fun i hi => far i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2) le_rfl
  exact h

/-- **headAdmit**: the first leg of `blocksOf` is admitted (`legAdmitted` at the head). -/
theorem headAdmit (dates : calendar s (s::ds)) (hs : s ≠ 32)
    (e : Wide.Repair.Hybrid.possible p r q v a w R (s::ds) us)
    (physical : ∀ i b,Models (a i) w b (X i b))
    (fin : ∀ i,(z i).honest (a i) w 36) (Nm : Finset (Fin n))
    (far : ∀ i∈Nm,¬ near (a i) w (s+4)) :
    Colors.Admits (namedCount Nm
      (((blocksOf r (Wide.Repair.missing a w R) X z (s::ds) us).headD (blankLeg n)).source r s))
      r s ((blocksOf r (Wide.Repair.missing a w R) X z (s::ds) us).headD (blankLeg n)) := by
  cases us with
  | nil => simp [Wide.Repair.Hybrid.possible] at e
  | cons y ys =>
    refine legAdmitted _ dates hs e physical fin ?_ Nm far
    simp only [blocksOf,List.headD_cons,List.zip_cons_cons]
    exact List.mem_cons_self

variable {K T : Finset (Fin n)} {S : Fin n → Finset Seed} {c : Fin n → Account}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named
variable {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ} {d : Fin n → ℚ}

/-- **revaluateCut**: `Named.revaluate` with the named cut on the first step. -/
theorem revaluateCut (nn : ∀ i,0 ≤ d i) (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p) {H : Fin n → Bool}
    {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ} {G : Lanes n → ℚ} {Adm : Lanes n → Leg n → Prop}
    (dates : calendar s (s::ds)) (good : ∀ i,sound (c i))
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (first : ∀ a : Lanes n,∀ U : Finset (Leg n),
      (∀ u∈U,u.source g s = a ∧ u.valid g q f s M ∧ Adm a u) →
        (∑ u∈U,ReturnCharge.revised g s u * F (s+4) u.next) ≤ G a)
    (localFees : rrecurring g q f M F ds)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm (s::ds) g q f M H j)
    (adm : ∀ j∈V,Adm (taggedStart g (s::ds) j) ((taggedRoute g (s::ds) j).headD (blankLeg n))) :
    ∑ j∈V,rtag Nm Rf d S c s g (s::ds) E j ≤ ∑ a∈A,opening Nm Rf d S c s a * G a := by
  have m (j) (hj : j∈V) := start (taggedStart g (s::ds) j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rsweepCut (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates first localFees a (taggedRoute g (s::ds))
      (V.filter (fun j => taggedStart g (s::ds) j=a)) ?_ ?_ ?_)
    (openingNN nn good rfnn a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [rtagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact adm j p
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

end Named
end Coins.Account

#print axioms Coins.Account.Colors.binsOn
#print axioms Coins.Account.Colors.legsOn
#print axioms Coins.Account.Colors.cutFirst
#print axioms Coins.Account.Colors.cutZeroFirst
#print axioms Coins.Account.rsweepCut
#print axioms Coins.Account.legAdmitted
#print axioms Coins.Account.headAdmit
#print axioms Coins.Account.Named.revaluateCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
