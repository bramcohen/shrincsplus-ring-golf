import Uniform2754ChainRimOffsetMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow.Adjusted
open Bands.Cohorts.Offset (used spent)
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)

theorem oldUpper :
    (L).card ≤ oldBound d ((detail 8 AF).base.three - Cohorts.Offset.used 8 AF b) ((detail 7 g).base.three - Cohorts.Offset.used 7 g p) ∧
    (M).card ≤ oldBound d ((detail 8 AF).three - Cohorts.Offset.spent 8 AF b) ((detail 7 g).three - Cohorts.Offset.spent 7 g p) := by
  have v : (Cohorts.released 5 g ∩ CO).card ≤ ((detail 8 AF).base.three - Cohorts.Offset.used 8 AF b) := by
    rw [restrictedRelease (by decide : 5<7)]
    rw [card_sdiff]; exact le_rfl
  have w : (Cohorts.marked 5 g ∩ CO).card ≤ ((detail 8 AF).three - Cohorts.Offset.spent 8 AF b) := by
    rw [restrictedMark (by decide : 5<7)]
    rw [card_sdiff]; exact le_rfl
  have y : (Cohorts.released 4 g ∩ CO).card ≤ (detail 7 g).base.three - Cohorts.Offset.used 7 g p := by
    rw [restrictedRelease (by decide : 4<7),Cohorts.retained 4 (by decide : 4<7)]
    refine (card_le_card sdiff_subset).trans ?_
    rw [card_sdiff]; exact le_rfl
  have z : (Cohorts.marked 4 g ∩ CO).card ≤ (detail 7 g).three - Cohorts.Offset.spent 7 g p := by
    rw [restrictedMark (by decide : 4<7),Cohorts.markStays g p (by decide : 4<7)]
    refine (card_le_card sdiff_subset).trans ?_
    rw [card_sdiff]; exact le_rfl
  unfold subsetOf old flagged oldBound
  rw [restrictedCard,restrictedCard]
  split
  · rw [union_inter_distrib_right,union_inter_distrib_right]
    exact ⟨(card_union_le _ _).trans (Nat.add_le_add v y),
      (card_union_le _ _).trans (Nat.add_le_add w z)⟩
  exact ⟨v,w⟩

#print axioms sixExact
def terminal (q : ℕ) (d : Fin 4) (seven eight : Marked)
    (sent act live late hit c7 z7 c8 z8 : ℕ) : Cell :=
  let count := seven.base.lit + sent
  let C := q - (count + act)
  let R := count - eight.base.lit
  let a := eight.base.two - late
  let f := eight.two - hit
  let y := min (C - a) (oldBound d (eight.base.three-c8) (seven.base.three-c7))
  let l := min y (oldBound d (eight.three-z8) (seven.three-z7))
  let ctx : Context := ⟨q,C,R,q-live,q-live-C+a,live,2,five C a f y l⟩
  let on := eight.base.lit+act
  ⟨ctx,if on ≤ 5 then on else min q (blockLimit on),count*(2^(d.val+1)-2),
   fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2)⟩

theorem toTerminal (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 AF)
    (pay : 0 < ∏ x,Wide.fee u 8 (AF x) (b x)) :
    ∃ P : Prices (clearLast (r:=Choice.plain ∘ p) hb) d,
      physical P (Fintype.card H) 2 =
       terminal (Fintype.card H) d (detail 7 g) (detail 8 AF)
        (Bands.activations g p) (Bands.activations AF b)
        (Cohorts.live (Cohorts.moved 8 AF b)).card (Cohorts.late 8 AF b) (Cohorts.hits 8 AF b)
        (Cohorts.Offset.used 7 g p) (Cohorts.Offset.spent 7 g p) (Cohorts.Offset.used 8 AF b) (Cohorts.Offset.spent 8 AF b) := by
  let z := clearLast (r:=Choice.plain ∘ p) hb
  let y := min ((CO).card - (X).card) (oldBound d ((detail 8 AF).base.three - Cohorts.Offset.used 8 AF b) ((detail 7 g).base.three - Cohorts.Offset.used 7 g p))
  let l := min y (oldBound d ((detail 8 AF).three - Cohorts.Offset.spent 8 AF b) ((detail 7 g).three - Cohorts.Offset.spent 7 g p))
  have ly : (L).card ≤ y := by
    refine le_min ?_ (oldUpper (p:=p) (b:=b) (d:=d) (g:=g)).1
    have sub : (L) ⊆ univ \ X := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,fun x => ?_⟩
      have p6 := (mem_filter.mp x).2
      have hy := (mem_filter.mp hi).2
      unfold old at hy
      split at hy
      · rcases mem_union.mp hy with h5|h4
        · exact distinct h5 p6 (by decide)
        exact distinct h4 p6 (by decide)
      exact distinct hy p6 (by decide)
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe] using card_le_card sub
  have ml : (M).card ≤ l := by
    refine le_min ((card_le_card ?_).trans ly) (oldUpper (p:=p) (b:=b) (d:=d) (g:=g)).2
    exact fun _ hi => mem_filter.mpr ⟨mem_univ _,markedSub d g (mem_filter.mp hi).2⟩
  obtain ⟨P,hP⟩ := promotions z ok ly ml (min_le_left ..) (min_le_left ..)
  refine ⟨P,?_⟩
  obtain ⟨e1,e2,e3⟩ := counts ok hr hb pay
  obtain ⟨s1,s2⟩ := sixExact (g:=g) (b:=b) (p:=p)
  have a := ageTotal z ok
  change _ = _ + (X).card at a
  unfold physical Prices.ctx context fineLimit rosterLimit
  dsimp only
  rw [hP,firstPaid hr,darkCount,lastCount,a]
  unfold l y
  rw [s1,s2,e1,e2,e3]
  simp only [duePaid]
  rfl

def directWord (q : ℕ) (d : Fin 4) : Cohorts.Offset.WordPrice :=
  fun seven m k a t h c7 z7 tag v c n u r c8 z8 =>
   (terminal q d seven (seven.step k a t h tag) a n c u r c7 z7 c8 z8).bill q d m v (program q d)

def candidate : Band → Cohorts.Offset.Tables := fun _ _ q d => directWord q d

theorem validated [Fact _root_.Uniform2754.WarmReplay] : ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.GuideCheck guide i n d j (candidate j i n d) := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨P,hP⟩ := toTerminal (d:=d) well hr hz pay
  rw [Fintype.card_fin] at hP
  refine tariffsFromRun P hu well.ready (by simpa using hi) (w:=2)
    (fun _ hx => directSlot well hr hz hx hu) ?_
  change Check n d m (program n d) (fun v =>
     Bands.Cohorts.Offset.profile z (Cohorts.moved 7 g r)
       (Bands.Cohorts.Offset.lookup g r m (candidate j i n d) v)) (physical P n 2)
  rw [hP,nextMarks well hr 7 rfl m tr.ne']
  exact fun _ => le_max_right ..

end PackedRow.Adjusted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
