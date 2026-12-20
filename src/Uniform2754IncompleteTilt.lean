import Uniform2754IncompleteReuse
import Uniform2754IncompleteBooks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}

def lowNeed (n t h : ℕ) (g : ℤ) :=
  (g*size h).toNat - Wave.residual n (_root_.Uniform2754.IncompleteBooks.counts n) t h (g*size h).toNat

theorem lowResidual (lo : 4 ≤ n) (hi : n ≤ 28) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    (unpaid f p t h g).card ≤ Wave.residual n (_root_.Uniform2754.IncompleteBooks.counts n) t h (g*size h).toNat := by
  obtain ⟨_,bill⟩ := _root_.Uniform2754.IncompleteBooks.checked n lo hi
  have frontier (x : ℤ) (m : x∈unpaid f p t h g) : f.openSite p t (46-t) h x := by
    obtain ⟨hy,u⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) x a b).resolve_left u
  have late : (unpaid f p t h g).card ≤ Wave.residual n (_root_.Uniform2754.IncompleteBooks.counts n) t h (g*size h).toNat := by
    rw [Wave.residual]
    split
    · rename_i last
      have z : unpaid f p t h g=∅ := by
        apply eq_empty_of_forall_notMem
        intro x m
        obtain ⟨_,_,e,b⟩ := frontier x m
        rw [show 46-t-h=0 by omega,Contacts.Joined] at e
        exact b e
      simp [z]
    apply Wave.Cyclic.vacanciesFirst (f:=f) (p:=p) (t:=t) (h:=h) (l:=0) (w:=(g*size h).toNat)
      (Reentry.Ordinary2754.forecast n (by omega) hi).limits bill time (by omega) (by omega) _ _ frontier
    rw [zero_add,Int.toNat_of_nonneg (Int.mul_pos hg (size_pos h)).le]
    exact filter_subset _ _
  exact late

/-- A rational tilt base of at least one suffices at all served loads. -/
theorem lowExpand (lo : 4 ≤ n) (hi : n ≤ 28) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) {q : ℚ} (hq : 1 ≤ q) :
    q^(lowNeed n t h g) ≤ ∑ b∈(slotsHere g h).powerset,
      factor q g h b * Masks.ind (licensed f p t g b) := by
  let s := occupied f p t h g
  have sub : s ⊆ slotsHere g h := filter_subset _ _
  have a : licensed f p t g s := assignSlots hg sites
  have price : lowNeed n t h g ≤ ∑ z∈s,slotWeight g h z := by
    have area := slotArea (f:=f) (p:=p) (t:=t) (h:=h) (g:=g)
    have bound := lowResidual lo hi l r hg time sites
    unfold lowNeed s
    omega
  refine le_trans (pow_le_pow_right₀ hq price) ?_
  rw [multiplied]
  have mon : s.powerset ⊆ (slotsHere g h).powerset := by
    intro x hx
    exact mem_powerset.mpr ((mem_powerset.mp hx).trans sub)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg mon ?_)
  · apply sum_le_sum
    intro b hb
    have e := shrinkLicense (show licensed f p t g s from a) (mem_powerset.mp hb)
    simp [Masks.ind,e]
  intro s _ _
  exact mul_nonneg (factorNN hq _ _ _) (by unfold Masks.ind;split <;> norm_num)


#print axioms lowExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Finset Batch OrbitLimits OrbitLimits.Suffix OrbitLimits.Suffix.AnyCut
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2754.IncompleteRows (premium)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {k : Fin 3} {i n : ℕ} {x : Ticket}

theorem tiltSites {I : Type} (S : Finset I) (L : I → Instance n i)
    (H : Finset (Term k n i x)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (p : ℚ≥0) (hp : 0 < p)
    (a : Grouped.Shape) (same : Grouped.agrees S L a)
    (l : List Spot) (hd : l.length ≤ n)
    (last : ∀ t∈S, GapEdges.survivors ((L t).listed.map SheetMass.bare)
      (GapEdges.seen (L t).listed) = l)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    (C : ℚ) (pos : 0 ≤ C)
    (paid : ∑ t∈S,(L t).mult*(L t).d.prior ≤ C * moment H l.length) :
    (∑ t∈S,(L t).mult*(L t).d.mass s) ≤
      (C * (premium M n 0 p : ℚ) * (p:ℚ)^l.length) *
        Extra.roll (p:ℚ) (SheetMass.slotRate a.y) l s := by
  let F := SheetMass.shifted s.card l.length (n-l.length)
  let E := SheetMass.expand F (SheetMass.slotRate a.y) l s
  have nonneg : 0 ≤ E :=
    (SheetMass.shiftedNN _ _ _ _).trans (SheetMass.extra (f:=F) (SheetMass.shiftedNN _ _ _)
      (fun _ _ => followNN ..) l s)
  refine le_trans (b:=(∑ t∈S,(L t).mult*(L t).d.prior)*E) ?_
    ((mul_le_mul_of_nonneg_right paid nonneg).trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨g,h,y,_⟩ := same t ht
    have u := (L t).d.pairedMass (s:=s) (by rw [g,h];exact sub)
    have degree : (code (L t).listed).degree = l.length :=
      (GapEdges.plan (L t).d).lastLength.symm.trans (congrArg List.length (last t ht))
    rw [RawGroups.unspent,degree,last t ht,y] at u
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left u (L t).nn
  rw [mul_assoc, mul_assoc C _ ((p:ℚ)^l.length),mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ pos
  have eq := SheetMass.gather ({()} : Finset Unit) (fun _ => F)
    (fun _ => moment H l.length) l a.y s
  simp only [sum_singleton] at eq
  unfold E
  rw [eq]
  apply SheetMass.compare
  intro b _
  refine (leafBound H M stored s.card l.length b hd).trans ?_
  rw [mul_assoc,←pow_add]
  unfold leaf
  split
  · rename_i h
    have mem : l.length+b ∈ range (n+1-0) := mem_range.mpr (by omega)
    have q : M (l.length+b+0) / p^(l.length+b) ≤ premium M n 0 p :=
      le_sup (f:=fun j => M (j+0) / p^j) mem
    exact_mod_cast (div_le_iff₀ (pow_pos hp _)).mp q
  positivity

#print axioms tiltSites
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped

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


namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

open Stopped
open _root_.Uniform2754.IncompleteRows (premium)
variable {targetTicket : Ticket}

theorem tilted
    (H : Finset (Stopped.Term k n j targetTicket)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (p : ℚ≥0) (hp : 0 < p)
    (a : Grouped.Shape) (same : Grouped.agrees S L a)
    (l : List Spot) (hd : l.length ≤ n)
    (last : ∀ t∈S, GapEdges.survivors ((L t).listed.map SheetMass.bare)
      (GapEdges.seen (L t).listed) = l)
    (C : ℚ) (pos : 0 ≤ C)
    (paid : ∑ t∈S,(L t).mult*(L t).d.prior ≤ C * moment H l.length) :
    ∀ (c x : ℚ), 1 ≤ c → 0 ≤ x → ∀ (Z : Scale) (b : ℕ), 0 < x^b →
    inputs S L c Z b ≤ (C * (premium M n 0 p : ℚ) * (p:ℚ)^l.length) *
      (upper {a with marks:=l} c p x (read Z b) / x^b) := by
  intro c x hc hx Z b nz
  have ha : 0 ≤ C * (premium M n 0 p : ℚ) * (p:ℚ)^l.length := by positivity
  have ho : 0 ≤ (p:ℚ) := by positivity
  let V := read Z b
  let cost := fun s => subsetCost s (fun z : Spot => V z.1) b
  let D := slotsHere a.g a.h
  have hv (t) : 0 ≤ V t := by
    unfold V read
    split
    · exact zero_le_one
    exact Z.nn _ _
  have non (s : Finset Spot) : 0 ≤ cost s := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _
  have deltaNN (z) : 0 ≤ supplement a c x V z :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hc)) (add_nonneg zero_le_one (mul_nonneg hx (hv _)))
  have hr (i z) : 0 ≤ SheetMass.slotRate a.y i z := followNN ..
  have eq : inputs S L c Z b = ∑ s∈D.powerset,
      factor c a.g a.h s * (∑ i∈S,(L i).mult*(L i).d.mass s) * cost s := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i h => ?_
    obtain ⟨g,t,_⟩ := same i h
    rw [Plan.terms,g,t,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold Plan.importance
    rw [g,t]
    unfold cost V
    ring
  rw [←mul_div_assoc,le_div_iff₀ nz,eq,sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ho deltaNN hr l D) ha)
  rw [Extra.total,mul_sum]
  refine sum_le_sum fun s h => ?_
  have m := Stopped.tiltSites S L H M stored p hp a same l hd last s (mem_powerset.mp h) C pos paid
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Plan.markBound s hx V hv b) (mul_nonneg (factorNN hc _ _ _)
    (sum_nonneg (fun i _ => mul_nonneg (L i).nn ((L i).d.massNN _))))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (factorNN hc _ _ _))
    (prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg hx (hv _)))).trans (le_of_eq ?_)
  simp only [supplement,prod_mul_distrib,factor]
  ring
#print axioms tilted
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
