import Uniform2754OrdinaryHistoryProbeRimPast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {u : ↥(entire w)} {P Q : Finset Probe}

theorem priced (tot : ∑ j,v j=1) (h : past S P t) (time : t ≤ 36+u.val.1.val) :
    Center.occupancy v S w ranks (P ∪ Q) u =
      if stopped P w (36+u.val.1.val) u.val.2 then 1 else Center.occupancy v S w ranks Q u := by
  have k (z : Pattern u.val) (j : J) :
      (∀ q ∈ P,q ∉ recorded w ranks S (some ⟨u,z⟩,j)) ↔
      ¬stopped P w (36+u.val.1.val) u.val.2 := by
    simpa using not_congr (earlier ranks h time z j)
  by_cases b : stopped P w (36+u.val.1.val) u.val.2
  · simp only [Center.occupancy,forall_mem_union,k,b,not_true_eq_false,false_and,
      if_false,if_true,←sum_div,tot,sum_const,card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_one,div_self (by positivity)]
  simp only [Center.occupancy,forall_mem_union,k,b,not_false_eq_true,true_and,if_false]

theorem outsideFee (hi : t ≤ 44) (time : t ≤ 36+u.val.1.val)
    (later : ∀ q ∈ Q,future t q)
    (out : ¬insideFrame w t (36+u.val.1.val) u.val.2) :
    Center.occupancy v S w ranks Q u=0 := by
  apply sum_eq_zero
  intro z _
  apply sum_eq_zero
  intro j _
  apply if_pos
  intro q hq g
  obtain ⟨a,k,f⟩ := reportExist u z
  have b := (mem_filter.mp g).1
  rw [←f] at g
  exact out (service f time hi ((exactRecord k b).mp g) (later q hq))
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

theorem makeIndex (n j : ℕ) (lo : 0 < j) (hi : j < 2^n) :
    ∃ e : Boundary,layer e=n ∧ Seam.Tree.index e=j := by
  induction n generalizing j with
  | zero => simp at hi;omega
  | succ n ih =>
    rw [pow_succ] at hi
    rcases lt_trichotomy j (2^n) with h|h|h
    · obtain ⟨e,l,i⟩ := ih j lo h
      exact ⟨.inside false e,by simp [layer,l],by simp [Seam.Tree.index,i]⟩
    · exact ⟨.joint n,rfl,h.symm⟩
    obtain ⟨e,l,i⟩ := ih (j-2^n) (by omega) (by omega)
    exact ⟨.inside true e,by simp [layer,l],by simp [Seam.Tree.index,i,l];omega⟩

theorem splitMark (x : Site) (h : j ≤ 2^(n+1)) :
    ∃ b i,i ≤ 2^n ∧ mark x (n+1) j=mark (step x b) n i := by
  rw [pow_succ] at h
  by_cases k : j ≤ 2^n
  · exact ⟨false,j,k,by simp [above,offset]⟩
  exact ⟨true,j-2^n,by omega,by rw [above];simp [offset,Nat.add_sub_of_le (by omega : 2^n ≤ j)]⟩

theorem markFront (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (lo : 36 ≤ t) (b : j ≤ 2^n) :
    frontier w (t+n-36) (mark x n j) := by
  induction n generalizing t x j with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨x,h,?_⟩
    simp only [mark,pow_zero,mul_one,AliasSite,Geometry.same] at b ⊢
    omega
  | succ n ih =>
    obtain ⟨r,i,k,e⟩ := splitMark x b
    rw [e,show t+(n+1)=t+1+n by omega]
    exact ih (branchStep lo h) (by omega) k

theorem targetMark (w : Path) (lo : 36 ≤ t) (b : j ≤ 2^n) :
    frontier w (t+n-36) (mark (w.site t) n j) := by
  have q := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at q
  exact markFront q lo b
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

abbrev StampKey (w : Path) := ↥(entire w)
def stamp (u : StampKey w) := 36+u.val.1.val
def pt (u : StampKey w) := u.val.2
def activeAt (w : Path) (t : ℕ) := univ.filter fun u : StampKey w =>
  t ≤ stamp u ∧ insideFrame w t (stamp u) (pt u)
def primaryAt (w : Path) (t : ℕ) := (activeAt w t).filter fun u => stamp u=t

def departure (w : Path) (t n : ℕ) :=
  mark (Sibling w t) n (offset n (!(w.dir t)))
def exitAt (w : Path) (t : ℕ) := univ.filter fun u : StampKey w =>
  t < stamp u ∧ pt u=departure w t (stamp u-(t+1))

variable {u : StampKey w}
theorem liveMark :
    u ∈ activeAt w t ↔ t ≤ stamp u ∧ insideFrame w t (stamp u) (pt u) := by
  simp [activeAt]
theorem leavesMark :
    u ∈ exitAt w t ↔ t < stamp u ∧ pt u=departure w t (stamp u-(t+1)) := by
  simp [exitAt]
theorem stampLimit (u : StampKey w) : 36 ≤ stamp u ∧ stamp u ≤ 45 := by
  unfold stamp;omega

theorem initial (w : Path) : activeAt w 36=univ := by
  ext u
  rw [liveMark,iff_true_intro (stampLimit u).1,true_and,iff_true_intro (mem_univ u),
    iff_true,insideFrame,stamp,Nat.add_sub_cancel_left]
  obtain ⟨x,⟨z,l,h,g⟩,a⟩ := entireFront w u.val u.property
  have k : z.toNat < 2^u.val.1.val := by
    unfold Geometry.size at h
    exact_mod_cast (show (z.toNat:ℤ)<2^u.val.1.val by omega)
  change AliasSite (pt u) x at a
  have q : (x.val:ℤ) = ((w.site 36).val * (2:ℤ)^u.val.1.val + z) % 2049 := by
    unfold Geometry.same Geometry.size at g
    rw [mul_comm] at g
    omega
  rcases a with a|a
  · refine ⟨z.toNat,k.le,Fin.ext ?_⟩
    simp only [mark]
    unfold Geometry.same at a
    apply Int.ofNat_inj.mp
    push_cast
    omega
  refine ⟨z.toNat+1,k,Fin.ext ?_⟩
  simp only [mark]
  unfold Geometry.same at a
  apply Int.ofNat_inj.mp
  push_cast
  omega
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem strict (lo : 36 ≤ t) :
    u ∈ Seam.Tree.sitesOf w lo ↔ t < stamp u ∧
    ∃ j,0 < j ∧ j < 2^(stamp u-(t+1)) ∧ pt u=mark (Sibling w t) (stamp u-(t+1)) j := by
  constructor
  · intro g
    obtain ⟨e,_,rfl⟩ := mem_image.mp g
    have k : stamp (Seam.Tree.position w lo e) = t+1+layer e.val := by
      simp only [stamp,Seam.Tree.position];omega
    have q := indexBound e.val
    rw [k,Nat.add_sub_cancel_left]
    exact ⟨by omega,Seam.Tree.index e.val,q.1,q.2,rfl⟩
  rintro ⟨g,i,h,k,p⟩
  obtain ⟨e,l,rfl⟩ := makeIndex _ _ h k
  refine Seam.Tree.interior lo e ?_ ?_
  · change stamp u=t+1+layer e
    omega
  rw [←l] at p
  exact p

theorem disjointOut (lo : 36 ≤ t) : Disjoint (Seam.Tree.sitesOf w lo) (exitAt w t) := by
  rw [disjoint_left]
  intro u g b
  obtain ⟨q,i,l,h,p⟩ := (strict lo).mp g
  obtain ⟨_,z⟩ := leavesMark.mp b
  have k := stampLimit u
  have e := distinct (by omega) h.le (smallOffset _ _) (p.symm.trans z)
  cases a : w.dir t <;> simp [a,offset] at e <;> omega

theorem childSide (lo : 36 ≤ t) (g : u ∈ Seam.Tree.sitesOf w lo ∪ exitAt w t) :
    t < stamp u ∧ ∃ j,j ≤ 2^(stamp u-(t+1)) ∧
       j ≠ offset (stamp u-(t+1)) (w.dir t) ∧
       pt u=mark (Sibling w t) (stamp u-(t+1)) j := by
  rcases mem_union.mp g with h|h
  · obtain ⟨q,i,l,k,p⟩ := (strict lo).mp h
    exact ⟨q,i,k.le,by cases w.dir t <;> simp [offset] <;> omega,p⟩
  obtain ⟨q,p⟩ := leavesMark.mp h
  exact ⟨q,_,smallOffset _ (!(w.dir t)),by cases w.dir t <;> simp [offset];exact Ne.symm (by positivity),p⟩
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem divide (lo : 36 ≤ t) (future : t < stamp u) :
    u ∈ activeAt w t ↔ u ∈ activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t) := by
  let d := stamp u-(t+1)
  have k := stampLimit u
  have h : d+1 ≤ 9 := by dsimp [d];omega
  have m : stamp u-t=d+1 := by dsimp [d];omega
  constructor
  · intro hu
    obtain ⟨_,i,l,e⟩ := liveMark.mp hu
    rw [m] at l e
    obtain ⟨b,j,g,p⟩ := splitMark (w.site t) l
    rw [p] at e
    by_cases hb : b=w.dir t
    · subst b
      exact mem_union_left _ (liveMark.mpr ⟨by omega,j,g,by rw [w.follows];exact e⟩)
    have he : b=(!(w.dir t)) := by cases b <;> cases hb' : w.dir t <;> simp [hb'] at hb ⊢
    subst b
    by_cases q : j=offset d (w.dir t)
    · subst j
      have a := (crossing _ h (w.site t) (w.dir t) _ _
          (smallOffset _ (!(w.dir t))) g).mpr ⟨rfl,rfl⟩
      exact mem_union_left _ (liveMark.mpr ⟨by omega,_,smallOffset _ (!(w.dir t)),
        by rw [w.follows];exact e.trans a.symm⟩)
    apply mem_union_right
    by_cases z : j=offset d (!(w.dir t))
    · subst j
      exact mem_union_right _ (leavesMark.mpr ⟨future,e⟩)
    apply mem_union_left
    refine (strict lo).mpr ⟨future,j,?_,?_,e⟩
    all_goals cases a : w.dir t <;> simp [a,offset] at q z <;> dsimp [d] at * <;> omega
  intro hu
  refine liveMark.mpr ⟨future.le,?_⟩
  rcases mem_union.mp hu with u|u
  · exact climb w future (liveMark.mp u).2
  obtain ⟨_,j,l,_,p⟩ := childSide lo u
  rw [insideFrame,m]
  have z := smallOffset d (!(w.dir t))
  refine ⟨offset d (!(w.dir t))+j,by rw [pow_succ];dsimp [d] at *;omega,?_⟩
  rw [←above]
  exact p

theorem disjointNext (lo : 36 ≤ t) :
    Disjoint (activeAt w (t+1)) (Seam.Tree.sitesOf w lo ∪ exitAt w t) := by
  rw [disjoint_left]
  intro u a g
  obtain ⟨h,i,l,e⟩ := liveMark.mp a
  obtain ⟨_,j,k,b,p⟩ := childSide lo g
  rw [w.follows] at e
  have z := stampLimit u
  exact b ((crossing _ (by omega) _ _ _ _ l k).mp (e.symm.trans p)).2
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem components (w : Path) (lo : 36 ≤ t) :
    activeAt w t = primaryAt w t ∪
        (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) := by
  ext u
  have h : u ∈ (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) → t < stamp u := by
    intro q
    rcases mem_union.mp q with g|g
    · exact (liveMark.mp g).1
    exact (childSide lo g).1
  rw [mem_union,primaryAt,mem_filter]
  by_cases m : t < stamp u
  · rw [←divide lo m]
    tauto
  have k : u ∈ activeAt w t → stamp u=t := by
    intro g
    exact le_antisymm (by omega) (liveMark.mp g).1
  tauto

theorem splitSum (lo : 36 ≤ t) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w t,g u) =
      (∑ u ∈ primaryAt w t,g u) + ((∑ u ∈ activeAt w (t+1),g u) +
        ((∑ u ∈ Seam.Tree.sitesOf w lo,g u)+(∑ u ∈ exitAt w t,g u))) := by
  have e : Disjoint (primaryAt w t)
        (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) := by
    rw [disjoint_left]
    intro u a h
    have q := (mem_filter.mp a).2
    rcases mem_union.mp h with b|b
    · have := (liveMark.mp b).1
      omega
    exact (childSide lo b).1.ne q.symm
  rw [components _ lo,sum_union e,sum_union (disjointNext lo),sum_union (disjointOut lo)]
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem makeExit (w : Path) (lo : 36 ≤ t) (h : n < 45-t) :
    ∃ u ∈ exitAt w t,stamp u=t+1+n := by
  have p := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at p
  have f : frontier w (t+1+n-36) (departure w t n) :=
    markFront (branchStep lo p) (by omega) (smallOffset _ _)
  let u : StampKey w := ⟨(⟨t+1+n-36,by omega⟩,departure w t n),mem_filter.mpr ⟨mem_univ _,f⟩⟩
  have k : stamp u=t+1+n := by simp only [stamp,u];omega
  refine ⟨u,leavesMark.mpr ⟨by omega,?_⟩,k⟩
  rw [k,Nat.add_sub_cancel_left]
  rfl

theorem stampEq (x y : StampKey w) (g : stamp x=stamp y) (h : pt x=pt y) : x=y :=
  Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel g)) h)

theorem sumExit (lo : 36 ≤ t) (g : StampKey w → ℚ) (d : ℕ) (k : d ≤ 45-t)
    (fee : ∀ u ∈ exitAt w t,g u = if stamp u-(t+1)<d then 1 else 0) :
    (∑ u ∈ exitAt w t,g u) = d := by
  rw [sum_congr rfl fee,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  refine Eq.trans ?_ (card_range d)
  apply card_bij (fun u _ => stamp u-(t+1))
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · intro x hx y hy e
    obtain ⟨a,b⟩ := leavesMark.mp (mem_filter.mp hx).1
    obtain ⟨c,f⟩ := leavesMark.mp (mem_filter.mp hy).1
    exact stampEq x y (by omega) (by rw [b,f,e])
  intro i hi
  rw [mem_range] at hi
  obtain ⟨u,hu,p⟩ := makeExit (n:=i) w lo (by omega)
  exact ⟨u,mem_filter.mpr ⟨hu,by omega⟩,by omega⟩
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem departFee (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t<44)
    (h : reached R w t U) (old : past S R t)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q)
    (hu : u ∈ exitAt w t) :
    Center.occupancy v S w ranks ((R ∪ Seam.Tree.family t (Seam.Tree.paths X)) ∪ Q) u =
      if stamp u-(t+1)<lost U (w.dir t) X then 1 else 0 := by
  obtain ⟨m,e⟩ := leavesMark.mp hu
  have k := stampLimit u
  have notin : ¬insideFrame w (t+1) (stamp u) (pt u) := fun g =>
    (disjoint_left.mp (disjointNext lo)) (liveMark.mpr ⟨m,g⟩) (mem_union_right _ hu)
  rw [priced v ranks tot (pastAdd old lo hi hx ok) m,
    outsideFee v ranks (by omega : t+1 ≤ 44) m later notin]
  have z : stopped (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) w (stamp u) (pt u) ↔
      stamp u-(t+1)<lost U (w.dir t) X := by
    let d := stamp u-(t+1)
    have l : t+1+d=stamp u := by dsimp [d];omega
    have a := h (d+1) (by omega) (offset d (!(w.dir t))+offset d (!(w.dir t)))
      (by have := smallOffset d (!(w.dir t));rw [pow_succ];omega)
    rw [show t+(d+1)=t+1+d by omega,←above] at a
    rw [e]
    change stopped _ _ _ (departure w t d) ↔ d<_
    conv => lhs;arg 3;rw [←l]
    rw [addTree]
    unfold departure Sibling
    rw [a]
    exact loseStep U X _ _ (by omega) (fun ys hy => by
      rw [(memWords _ _).mp (Seam.Tree.selected hx hy)];omega)
  change (if stopped _ _ (stamp u) (pt u) then (1:ℚ) else 0)=_
  rw [z]
  split_ifs <;> rfl
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def billed (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) (u : StampKey w) :=
  if flagged U (w.site t) (stamp u-t) (pt u) then 1 else Center.occupancy v S w ranks Q u

theorem billEq (tot : ∑ j,v j=1) (h : reached R w t U) (old : past S R t)
    (Q : Finset Probe) (hu : u ∈ activeAt w t) :
    billed v ranks S w t U Q u = Center.occupancy v S w ranks (R ∪ Q) u := by
  obtain ⟨g,i,k,e⟩ := liveMark.mp hu
  have z := stampLimit u
  have a := h (stamp u-t) (by omega) i k
  rw [Nat.add_sub_of_le g,←e] at a
  rw [billed,priced v ranks tot old g]
  change _ = if stopped _ _ (stamp u) (pt u) then (1:ℚ) else _
  rw [a]

theorem middle (tot : ∑ j,v j=1) (w : Path) (lo : 36 ≤ t) (hi : t<44)
    (old : past S R t) (hx : X ∈ Seam.Tree.all (45-t))
    (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q) :
    (∑ u ∈ Seam.Tree.sitesOf w lo,Center.occupancy v S w ranks
      (R ∪ Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) u) = (blocked X:ℚ) := by
  refine Eq.trans ?_ (used v ranks tot w lo hi hx (fun _ h => ok (mem_image_of_mem _ h)))
  apply sum_congr rfl
  intro u hu
  refine isolate v ranks w lo hi _ _ ?_ u hu
  intro ys
  have a : Probe.later t ys ∉ R := by
    intro k
    obtain ⟨_,_,d,_,g,e⟩ := old _ k
    exact g.ne (Probe.later.inj e).1.symm
  have b : Probe.later t ys ∉ Q := fun h => Nat.not_succ_le_self t (later _ h)
  simp only [mem_union,a,b,false_or,or_false]
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def panel (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) :=
  ∑ u ∈ activeAt w t,billed v ranks S w t U Q u

def pairBill (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) :=
  ∑ u ∈ primaryAt w t,billed v ranks S w t U Q u

theorem panelEq (tot : ∑ j,v j=1) (h : reached R w t U) (old : past S R t)
    (Q : Finset Probe) :
    panel v ranks S w t U Q =
    ∑ u ∈ activeAt w t,Center.occupancy v S w ranks (R ∪ Q) u :=
  sum_congr rfl fun _ hu => billEq v ranks tot h old Q hu

theorem update (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t<44)
    (h : reached R w t U) (old : past S R t)
    (bound : ∀ b,U b ≤ 46-t)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q) :
    panel v ranks S w t U (Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) =
      pairBill v ranks S w t U (Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) +
      (panel v ranks S w (t+1) (updateSpan U (w.dir t) X) Q +
        ((blocked X:ℚ)+lost U (w.dir t) X)) := by
  rw [panelEq v ranks tot h old,panelEq v ranks tot (carry lo h hx) (pastAdd old lo hi hx ok),
    ←union_assoc,splitSum lo,middle v ranks tot w lo hi old hx ok later]
  have k : lost U (w.dir t) X ≤ 45-t :=
    lostBound U X _ ((bound _).trans (by omega))
      (fun ys hy => (memWords _ _).mp (Seam.Tree.selected hx hy))
  rw [sumExit lo _ _ k (fun u hu => departFee v ranks tot lo hi h old hx ok later hu)]
  apply congrArg (fun z : ℚ => z + _)
  rw [union_assoc]
  exact sum_congr rfl fun _ hu => (billEq v ranks tot h old _ (mem_filter.mp hu).1).symm
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def pickups (X : ℕ → Leaves) (B : Finset Probe) (t : ℕ) : ℕ → Finset Probe
  | 0 => B
  | h+1 => Seam.Tree.family t (Seam.Tree.paths (X t)) ∪ pickups X B (t+1) h

theorem recent (X : ℕ → Leaves) (B : Finset Probe) (t n : ℕ)
    (base : ∀ q ∈ B,∀ k,future k q) :
    ∀ q ∈ pickups X B t n,future t q := by
  induction n generalizing t with
  | zero => exact fun q h => base q h t
  | succ n ih =>
    intro q h
    rw [pickups] at h
    rcases mem_union.mp h with a|a
    · obtain ⟨_,_,rfl⟩ := mem_image.mp a
      exact le_rfl
    have k := ih (t+1) q a
    cases q <;> simp only [future] at k ⊢ <;> first | trivial | omega

theorem rangeNext (hi : t<44) (bound : ∀ b,U b ≤ 46-t) (hx : X ∈ Seam.Tree.all (45-t))
    (r b : Bool) : updateSpan U r X b ≤ 46-(t+1) := by
  rw [updateSpan]
  split
  · have := bound r
    omega
  by_contra! h
  obtain ⟨v,hv⟩ := (Seam.Tree.reaches _ _ _).mp h
  have q := (memWords _ _).mp (Seam.Tree.selected hx hv)
  rw [List.length_append,List.length_replicate] at q
  omega

def tally (S : Finset Probe) (w : Path) (X : ℕ → Leaves) (B : Finset Probe) :
    ℕ → ℕ → Span → ℚ
  | t,0,U => panel v ranks S w t U B
  | t,n+1,U =>
    pairBill v ranks S w t U (pickups X B t (n+1)) +
      (tally S w X B (t+1) n (updateSpan U (w.dir t) (X t)) +
       ((blocked (X t):ℚ)+lost U (w.dir t) (X t)))

end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
