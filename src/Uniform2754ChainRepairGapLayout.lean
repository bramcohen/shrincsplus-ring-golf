import Uniform2754ChainRepairGapGeometry
import Uniform2754ChainRepairGapRoles
import Uniform2754ChainRepairGapClass
import Uniform2754ChainRepairOuterLayout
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


namespace GapEdges
def dist (y : ℤ) := min y (1024-y)
def raw (t : Tile) : ℚ :=
  if t.1=10 ∧ dist t.2<512 then (1/2:ℚ)^(1+Nat.log2 (2*(dist t.2).toNat+1)) else 0

def aliasFee (z : Tile) := min (raw z) (1/24)
theorem aliasNN (z : Tile) : 0 ≤ aliasFee z := by
  unfold aliasFee raw
  split <;> exact le_min (by positivity) (by norm_num)

theorem clip {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}
    (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j≤10) :
    charge (i,x) ≤ edge (i,x)*aliasFee (j,y) := by
  obtain ⟨e,g⟩ := side u v l h
  have sm := size_pos (9-i)
  have bound : dist y<512 ∧ (dist y).toNat < 2^(9-i) := by
    have z : dist y<512 ∧ dist y < size (9-i) := by unfold dist;omega
    refine ⟨z.1,?_⟩
    have k : ((dist y).toNat:ℤ) < size (9-i) := by omega
    unfold size at k
    exact_mod_cast k
  refine paired u v l h _ ?_
  unfold raw charge
  simp only [if_pos (show j=10 ∧ dist y<512 from ⟨e,bound.1⟩)]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have lg : Nat.log2 (2*(dist y).toNat+1)<10-i := by
    rw [Nat.log2_lt (by omega),show 10-i=9-i+1 by omega,pow_succ]
    omega
  omega
end GapEdges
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


namespace GapEdges
variable {xs : Demand n}
theorem Regular.pair (r : Regular xs) {a} (m : a∈repeatedSet xs) :
    charge (home xs a) ≤ edge (home xs a) * aliasFee (here xs a) := by
  obtain ⟨f,p,t,e⟩ := r.valid
  obtain ⟨u,w,lt⟩ := lateSpec m
  obtain ⟨b,g,_⟩ := headSpec a (mem_filter.mp m).1
  have h := (e _ b).2
  have v := (e _ u).2
  rw [g] at h
  rw [w] at v
  exact clip h v lt (Nat.le_of_lt_succ (e _ u).1)

theorem Regular.reuseBound (r : Regular xs) :
    (1/2:ℚ)^extraBits xs ≤ (∏ a∈owners xs,edge (home xs a)) * ∏ z∈seen xs,aliasFee z := by
  unfold extraBits seen
  rw [←prod_pow_eq_pow_sum,prod_image r.inj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (prod_le_prod_of_subset_of_one_le (show repeatedSet xs ⊆ owners xs from filter_subset _ _)
      (fun a _ => le_trans (by norm_num) (edgePos (home xs a))) (fun a _ _ => edgePos _))
    (prod_nonneg fun _ _ => aliasNN _))
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => by positivity) (fun _ h => r.pair h)
end GapEdges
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


namespace GapEdges
variable {xs : Demand n}
theorem Regular.costs (r : Regular xs) (o : ℚ) (h : 0 ≤ o) :
    (1/2:ℚ)^extraBits xs * o^(owners xs).card ≤
      (∏ z∈seen xs,aliasFee z) * ∏ z∈(xs.map forget).toFinset\seen xs,o*edge z := by
  rw [←r.firsts,prod_image r.headInj,prod_mul_distrib,prod_const]
  exact (mul_le_mul_of_nonneg_right r.reuseBound (pow_nonneg h (owners xs).card)).trans
    (le_of_eq (by ring))

def representative (S : Finset (Demand n)) (u : Pattern) :=
  if h : ∃ ys∈S,code ys=u then h.choose else []

theorem rep {S : Finset (Demand n)} {u} (m : u∈S.image code) :
    representative S u∈S ∧ code (representative S u)=u := by
  have e := mem_image.mp m
  rw [representative,dif_pos e]
  exact e.choose_spec

def layout (S : Finset (Demand n)) (l : List Tile)
    (regular : ∀ ys∈S,Regular ys) (shared : ∀ ys∈S,ys.map forget=l)
    (o : ℚ) (ho : 0 ≤ o) : RawGroups.Layout (S.image code) l.toFinset o where
  seen u := seen (representative S u)
  used u m := by
    have b := (rep m).1
    rw [←shared _ b]
    exact (regular _ b).subset
  unique := by
    intro u hu v hv e
    have a := (rep hu).1
    have b := (rep hv).1
    exact (rep hu).2.symm.trans ((classify (regular _ a) (regular _ b)
      ((shared _ a).trans (shared _ b).symm) e).trans (rep hv).2)
  aliasFee := aliasFee
  newFee z := o*edge z
  nn z := ⟨aliasNN _,mul_nonneg ho (le_trans (by norm_num) (edgePos z))⟩
  costs u m := by
    have a := (rep m).1
    have b := (regular _ a).costs o ho
    change (1/2:ℚ)^(code (representative S u)).bits * o^(code (representative S u)).degree ≤ _ at b
    rw [(rep m).2,shared _ a] at b
    exact b
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
