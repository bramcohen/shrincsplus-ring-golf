import Uniform2754ChainPrefixProofOpenSelect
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
theorem ownerBound (D : Finset (Fin n)) (A : Bucket n → Prop)
    (base : ∀ b, A b → history H b) (d : ℕ)
    (hits : ∀ b, A b → ∃ u ⊆ S, d ≤ u.card ∧ licensed f (Event.tapes k b) t g u)
    (v : Fin n → ℚ)
    (test : ∀ i∈D, ∀ z∈S, rateTest f k t g H i z (v i))
    (unused : ∀ i∉D, ∀ z∈S, rateTest f k t g H i z (1/2048)) :
    probability A ≤ (∏ i ∈ D, (1 + 4 * min 1 (S.card * v i))) *
      GapEdges.Tilt.binomial S.card (fun r =>
        probability (history H) * freshCount (univ \ D).card r) / 5^d := by
  let P := fun (_ : Fin n) => anyHit f t g S k
  let F := univ \ D
  let B := fun O V b => history (includeHits H P O) b ∧
    restricted f (Event.tapes k b) t g F V
  have chooseSets (b : Bucket n) (ab : A b) :
      ∃ O V, O ⊆ D ∧ V ⊆ S ∧ d ≤ O.card + V.card ∧ B O V b := by
    obtain ⟨u,hu,du,w⟩ := hits b ab
    obtain ⟨O,ho,V,hv,c,a,r⟩ := separateOwners D b u hu w
    exact ⟨O,V,ho,hv,du.trans c,(fun i => ⟨base b ab i,a i⟩),r⟩
  choose! O V pick using chooseSets
  refine GapEdges.Tilt.envelope A D S O V d (fun b h =>
    ⟨(pick b h).1,(pick b h).2.1,(pick b h).2.2.1⟩) B ?_
    (fun i => min 1 (S.card * v i)) (fun r => probability (history H) * freshCount F.card r) ?_
  · intro b h U hu W hw
    obtain ⟨a,c⟩ := (pick b h).2.2.2
    exact ⟨fun i => ⟨(a i).1,fun m => (a i).2 (hu m)⟩,restrictSmaller c hw⟩
  intro U hu W hw
  have dis : Disjoint F U := disjoint_left.mpr fun i hi he => (mem_sdiff.mp hi).2 (hu he)
  have rate := freshPositions (k:=k) f t g H S U F W dis
    (fun i hi z hz => unused i (mem_sdiff.mp hi).2 z (hw hz))
  have up := historyHit U U (Subset.refl _) H P
    (fun i => min 1 (S.card * v i)) (fun i hi => cappedHit f t g H S i (v i) (test i (hu hi)))
  have paid : probability (history (includeHits H P U)) ≤
      probability (history H) * ∏ i ∈ U, (min 1 (S.card * v i)) := by
    refine le_trans (probMono ?_) up
    intro b h
    exact ⟨fun i => (h i).1, fun i hi => mem_filter.mpr ⟨hi,(h i).2 hi⟩⟩
  refine rate.trans ((mul_le_mul_of_nonneg_right paid
    (by unfold freshCount;positivity : 0 ≤ freshCount F.card W.card)).trans ?_)
  exact le_of_eq (by dsimp [F];ring)
#print axioms ownerBound
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
