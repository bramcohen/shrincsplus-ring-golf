import Uniform2754ChainRepairGapPhysical
import Uniform2754ChainRepairOuterPool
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
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

structure Source (rates : Fin n → ℚ) where
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  time : Fin n → ℕ
  offset : Fin n → ℤ
  inner : Fin n
  full : ∀ a,a∈R∪U∪C
  left : Disjoint U R
  right : Disjoint C (R ∪ U)
  valid : ∀ a ∈ R, 1 ≤ time a ∧ time a  ≤  j+1 ∧ -4 ≤ offset a ∧ offset a ≤ 4
  site : ∀ a ∈ R,∀ z,d.A a z →
    (releaseFrame (Event.path k r) j (time a)).atSite 0 ((Event.path k z).site (time a)) (offset a)
  unique : ∀ a ∈ R, time a=j+1 → offset a=1 → a=inner
  stable : ∀ a ∈ R,∀ t,j+1 ≤ t → t ≤ j+11 → stableUntil k (time a) t (d.A a)
  untouched : ∀ a ∈ U,GapReceipt.Separate k r (d.A a)
  center : ∀ a ∈ C, ∀ z,d.A a z → (Event.path k z).site (j+1)=(Event.path k r).site (j+1)
  stay : ∀ a ∈ C,∀ t,j+1 ≤ t → t ≤ j+11 → stableUntil k (j+1) t (d.A a)
  priced : ∀ a,GapReceipt.tagRate j U C time offset a  ≤  rates a
  positive : ∀ a,1 ≤ rates a

theorem anyList {b : Bucket n} (h : history (markedHistory d.A xs k r j) b) :
    GapReceipt.Listed (firstFrame k r j) (Event.tapes k b) (j+1) 11 xs := by
  intro z m
  refine ⟨earlyMark d.pattern m,?_,?_,(h z.key).2 z m rfl⟩
  all_goals
    obtain ⟨a,g,x⟩ := mem_image.mp d.pattern
    have v := (mem_filter.mp g).2
    rw [←x,sideLists,dif_pos v] at m
    have e := v.2.choose_spec.choose_spec.1
    rcases List.mem_append.mp m with l|l
    · first | exact (Band.sided e.before z l).1.2.1 | exact (Band.sided e.before z l).1.2.2.1
    first | exact (Band.sided e.after z l).1.2.1 | exact (Band.sided e.after z l).1.2.2.1

theorem actualShape (b : Bucket n) (h : history (markedHistory d.A xs k r j) b) :
    shape k (Event.path k r) j xs b := fun z m => (h z.key).2 z m rfl

def adjustedRate (k : Fin 3) (j : ℕ) (rates : Fin n → ℚ) (a : Fin n) :=
  rates a * (degreeScale k.val (j+1)/2048)

theorem fixedPrior (rates : Fin n → ℚ) (s : d.Source rates) :
    d.prior  ≤  (probability d.target * probability (history d.A) * 2) *
      (∏ a∈owners xs,adjustedRate k j rates a) * returnPrice xs := by
  let P := history (markedHistory d.A xs k r j)
  have nn : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  by_cases ok : ∃ b,P b
  · obtain ⟨b,h⟩ := ok
    have e := d.anyList h
    let T := owners xs
    have eq : T=(s.R∩T)∪(s.U∩T)∪(s.C∩T) := by
      ext a
      have u := s.full a
      simp only [mem_inter,mem_union] at u ⊢
      tauto
    have own (a) (m : a∈(s.R∩T)∪(s.U∩T)∪(s.C∩T)) : a∈T := eq.symm ▸ m
    have age (a) (m : a∈T) := (e _ (headSpec a m).1).1
    have cap := d.early
    let v : GapReceipt.Description k n j xs.length r d.A rates T P :=
      {R:=s.R∩T,U:=s.U∩T,C:=s.C∩T,z:=HighSource.heads xs,r:=s.time,d:=s.offset,
       inner:=s.inner,height:=11,p:=Event.tapes k b,xs:=xs,size:=rfl,validCover:=e,cap:=le_rfl,
       split:=eq,left:=s.left.mono inter_subset_left inter_subset_left,
       right:=s.right.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left),
       marks:=fun a m => ⟨(headSpec a (own a m)).1,(headSpec a (own a m)).2.1⟩,
       bounds:=fun a m => by have := age a (own a m);omega,
       valid:=fun a m => s.valid a (mem_inter.mp m).1,
       site:=fun a m => s.site a (mem_inter.mp m).1 _ (h a).1,
       unique:=fun a m => s.unique a (mem_inter.mp m).1,
       stable:=fun a m => s.stable a (mem_inter.mp m).1 _ (by omega)
         (by have := age a (mem_inter.mp m).2;omega),
       untouched:=fun a m => s.untouched a (mem_inter.mp m).1,
       center:=fun a m => s.center a (mem_inter.mp m).1,
       stay:=fun a m => s.stay a (mem_inter.mp m).1 _ (by omega)
         (by have := age a (mem_inter.mp m).2;omega),
       covered:=by
         intro a m
         refine ⟨fun h => (m h).1,fun z u => ?_⟩
         exact (m z).2 _ (headSpec z u).1 (headSpec z u).2.1,
       priced:=fun a m => by simpa [GapReceipt.tagRate,m] using s.priced a}
    have u := GapReceipt.shapePrice v e le_rfl (by omega) (fun _ _ => rfl)
      (fun a _ => (d.vis a).later (Nat.le_add_right _ _))
    unfold prior
    refine le_trans (mul_le_mul_of_nonneg_left
      ((probMono (fun a m => ⟨m,d.actualShape a m⟩)).trans u) (probNN d.target)) (le_of_eq ?_)
    unfold adjustedRate
    ring
  have z : probability P=0 := by simp [probability,avg,Masks.ind,not_exists.mp ok]
  change probability d.target * probability P  ≤  _
  rw [z,mul_zero,bitsPrice]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (probNN _) (probNN _)) (by positivity))
    (prod_nonneg fun a _ => ?_)) (by positivity)
  have := s.positive a
  unfold adjustedRate
  positivity
#print axioms fixedPrior
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

