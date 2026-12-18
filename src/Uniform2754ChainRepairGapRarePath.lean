import Uniform2754ChainRepairGapRareRate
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


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

def levy (n R t h : ℕ) :=
  ∑ S∈subsequent n R t h,SheetMass.freshCount n S.card

theorem added (f : FrameOf) (g : ℤ) (S : Finset Spot)
    (tm : ∀ z∈S,j+12+d.w.depth+z.1 ≤ 46) :
    probability (fun z => history (markedHistory d.A xs k r j) z ∧
        licensed f (Event.tapes k z) (j+12+d.w.depth) g S) ≤
      probability (history (markedHistory d.A xs k r j)) * (∏ a,d.uplift a) *
        SheetMass.freshCount n S.card := by
  let H := markedHistory d.A xs k r j
  let t := j+12+d.w.depth
  have m : (Fintype.card (↥S ↪ Fin n):ℚ) = (n.descFactorial S.card:ℚ) := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  refine le_trans (bucketUnion _ univ
    (fun a : ↥S ↪ Fin n => history (held k f t g H (schedule a)))
    (fun _ => probability (history H)*((∏ a,d.uplift a)*(1/2048:ℚ)^S.card)) ?_ ?_) ?_
  · rintro z ⟨h,a,l⟩
    refine ⟨a,mem_univ _,fun v => ⟨h v,?_⟩⟩
    intro b hb
    obtain ⟨u,rfl,rfl⟩ := (scheduleIff a v b).mp hb
    exact l u
  · intro a _
    exact (SheetMass.charges f k t g H d.extraRate a (fun a z tz => d.extraTest f g a z
      (tm z tz))).trans (mul_le_mul_of_nonneg_left (d.extraBound S a) (probNN _))
  rw [sum_const,nsmul_eq_mul,card_univ,m,SheetMass.freshCount]
  unfold H
  exact le_of_eq (by ring)

theorem pathLevy (lo : 29 ≤ n) (hi : n ≤ 73) {R h : ℕ} (pos : 0<R)
    (endTime : j+12+d.w.depth+h ≤ 46) (space : (R:ℤ)*size h ≤ 1024)
    {p : ℚ} (path : Route n (j+1) 44 p) :
    d.residualPrice R ≤ d.prior * (∏ a,d.uplift a) *
      ((d.gapStarts R).card * levy n R (j+12+d.w.depth) h * p) := by
  let H := markedHistory d.A xs k r j
  let T := j+12+d.w.depth
  let D := subsequent n R T h
  have tm := d.w.time
  have early := d.early
  unfold residualPrice
  rw [mul_assoc ((d.gapStarts R).card:ℚ),mul_left_comm,
    ←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun a _ => ?_
  let f := align d.frame d.w.depth a
  let Y (z : Bucket n) := history H z ∧ ∃ S∈D,licensed f (Event.tapes k z) T R S
  have quote : probability Y ≤ probability (history H)*(∏ a,d.uplift a)*levy n R T h := by
    rw [levy,mul_sum]
    refine bucketUnion Y D (fun S z => history H z ∧ licensed f (Event.tapes k z) T R S) _
      (fun z hz => ?_) (fun S e => d.added f R S ?_)
    · obtain ⟨q,S,m,v⟩ := hz
      exact ⟨S,m,q,v⟩
    intro z m
    have := ((slotsMem _).mp ((mem_powerset.mp (mem_filter.mp e).1) m)).1
    omega
  refine le_trans (unrestricted (H:=d.target) lo hi (d.visibleQ.both
    (frameStable (by omega) k r)) path le_rfl Y _ ?_) ?_
  · intro x z v
    obtain ⟨⟨Q,hb,fr,pc,sh⟩,free⟩ := v
    exact ⟨⟨Q,fr⟩,⟨earlier hb fr sh,nextCover lo hi (by omega) (d.gapRoot ⟨Q,hb,fr,pc,sh⟩)
      d.w.inside tm d.w.space free pos endTime space⟩,pc.1.1.1.1.1⟩
  refine (mul_le_mul_of_nonneg_left quote (mul_nonneg (probNN _) (pathNN path))).trans (le_of_eq ?_)
  unfold prior H T
  ring
#print axioms pathLevy
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

