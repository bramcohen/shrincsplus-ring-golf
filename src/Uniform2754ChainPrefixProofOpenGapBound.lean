import Uniform2754ChainPrefixProofOpenArea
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


variable {j : ℕ} {xs ys : Demand n} {y g : ℤ}

def fixedGap (v : LateCount.Full.Population k n j x) (y g : ℤ) (xs ys : Demand n)
    (b : Bucket n) :=
  history v.H b ∧ Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys

theorem gapBound (v : LateCount.Full.Population k n j x) (l : 32 ≤ j) (u : j < 34)
    (small : g ≤ 28) {b : Bucket n} (witness : fixedGap v y g xs ys b) :
    let S := slotsHere g (46-(j+12))
    let D := (names (xs++ys)).toFinset
    let prior := probability (history v.H) * 2 *
      (∏ a ∈ owners (xs++ys), v.unit a) * returnPrice (xs++ys)
    probability (fixedGap v y g xs ys) ≤
      (∏ i ∈ D, (1 + 4 * min 1 (S.card * markRate (latest (xs++ys) i)))) *
      GapEdges.Tilt.binomial S.card (fun r => prior * freshCount (univ \ D).card r) / 5^(g.toNat+1) := by
  intro S D prior
  let f := frameHere (firstFrame k x j) y
  let H := markedHistory v.H (xs++ys) k x j
  have priorBound : probability (history H) ≤ prior := by
    refine le_trans (probMono ?_) (v.sideWithReturns u witness.1 witness.2 (xs++ys) (fun _ h => h))
    intro a ha
    exact ⟨fun i => (ha i).1,fun z m => (ha z.key).2 z m rfl⟩
  have last : 46-(j+12)=1 ∨ 46-(j+12)=2 := by omega
  have early (z : Cover.Mark (Fin n)) (h : z∈xs++ys) : z.i < 11 := by
    rcases List.mem_append.mp h with a|a
    · exact (Band.sided witness.2.before _ a).1.1
    exact (Band.sided witness.2.after _ a).1.1
  have hi (z : Spot) (hz : z∈S) : j+12+z.1 ≤ 46 := by
    have m := ((slotsMem _).mp hz).1
    omega
  have income := ownerBound (k:=k) f (j+12) g H S D (fixedGap v y g xs ys)
    (fun a h i => ⟨h.1 i,fun z hz e => by subst i; exact (GapEdges.sideMarker h.2 hz).2.2⟩)
    g.toNat.succ (by
      intro a h
      obtain ⟨w,rev,site,roots⟩ := Many.fromGap _ _ _ _ h.2
      have ss : g*size (46-(j+12)) ≤ 1024 := by
        rcases last with e|e <;> rw [e] <;> norm_num [size] <;> omega
      rw [show 46-(j+1)-11 = 46-(j+12) by omega] at roots
      have eq : f=w := sameFrame rev site
      rw [eq]
      exact finalSlots roots h.2.pos last ss)
    (fun a => markRate (latest (xs++ys) a))
    (fun a ha z hz => priorRate f g u early (prefixVisible v) a (List.mem_toFinset.mp ha) z (hi z hz))
    (fun a ha z hz => freshRate (releaseFresh (prefixVisible v)
      (fun h => ha (List.mem_toFinset.mpr h))) (hi z hz))
  apply income.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => by unfold markRate; positivity)
  unfold GapEdges.Tilt.binomial
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right priorBound (by unfold freshCount;positivity)) (by positivity)) (by positivity)
#print axioms gapBound
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

