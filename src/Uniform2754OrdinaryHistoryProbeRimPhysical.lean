import Uniform2754OrdinaryHistoryProbeRimTally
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
section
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

def Ready (S : Finset Probe) (X : ℕ → Leaves) :=
  ∀ t,36 ≤ t → t<44 → X t ∈ Seam.Tree.all (45-t) ∧
     Seam.Tree.family t (Seam.Tree.paths (X t)) ⊆ S

theorem pass (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t+n ≤ 44)
    (h : reached R w t U) (old : past S R t)
    (bound : ∀ b,U b ≤ 46-t)
    (X : ℕ → Leaves) (live : Ready S X) (B : Finset Probe)
    (base : ∀ q ∈ B,∀ k,future k q) :
    panel v ranks S w t U (pickups X B t n) = tally v ranks S w X B t n U := by
  induction n generalizing t U R with
  | zero => rw [pickups,tally]
  | succ n ih =>
    obtain ⟨hx,ok⟩ := live t lo (by omega)
    have follow := ih (t:=t+1) (by omega) (by omega) (carry lo h hx)
      (pastAdd old lo (by omega) hx ok) (rangeNext (by omega) bound hx _)
    rw [tally,pickups,update v ranks tot lo (by omega) h old bound hx ok
      (recent X B _ _ base),follow]

variable [DecidableEq J] (j0 : J)
theorem total (tot : ∑ j,v j=1) (w : Path)
    (X : ℕ → Leaves) (live : Ready S X) (B : Finset Probe)
    (base : ∀ q ∈ B,∀ k,future k q) :
    Center.margin j0 v S w ranks (pickups X B 36 8) =
      12 - tally v ranks S w X B 36 8 (fun _ => 0) := by
  have h : past S ∅ 36 := by simp [past]
  rw [←pass (n:=8) v ranks tot (by decide : 36 ≤ 36) (by decide) (beginAt w) h
    (fun _ => by decide) X live B base,panelEq v ranks tot (beginAt w) h,initial,
    empty_union,Center.marginEq j0 v S tot]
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

def seen (D : Finset Probe) (t : ℕ) :=
  (Seam.Tree.words (45-t)).filter fun ys => Probe.later t ys ∈ D
def decode (D : Finset Probe) (t : ℕ) :=
  (existsTree (show seen D t ⊆ Seam.Tree.words (45-t) from filter_subset _ _)).choose
def final (D : Finset Probe) := D ∩ guardSet

theorem decoded (D : Finset Probe) (t : ℕ) :
    decode D t ∈ Seam.Tree.all (45-t) ∧ Seam.Tree.paths (decode D t)=seen D t :=
  (existsTree (show seen D t ⊆ Seam.Tree.words (45-t) from filter_subset _ _)).choose_spec

theorem admissible (h : R ⊆ S) : Ready S (decode R) := by
  intro t _ _
  obtain ⟨e,f⟩ := decoded R t
  refine ⟨e,?_⟩
  rw [f]
  intro q hq
  obtain ⟨_,g,rfl⟩ := mem_image.mp hq
  exact h (mem_filter.mp g).2

theorem endOnly (D : Finset Probe) : ∀ q ∈ final D,∀ k,future k q := by
  intro q h k
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp h).2
  trivial

theorem onlyMembers (D : Finset Probe) (t n : ℕ) :
    pickups (decode D) (final D) t n ⊆ D := by
  induction n generalizing t with
  | zero => exact inter_subset_left
  | succ n ih =>
    rw [pickups]
    refine union_subset ?_ (ih _)
    rw [(decoded D t).2]
    intro q hq
    obtain ⟨_,g,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp g).2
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

theorem recovered (need : ∀ q ∈ S,required q) (h : R ⊆ S) :
    pickups (decode R) (final R) 36 8 = R := by
  refine Subset.antisymm (onlyMembers _ _ _) ?_
  have take (n t : ℕ) (m : t+n=44) :
      ∀ q ∈ R,future t q → q ∈ pickups (decode R) (final R) t n := by
    induction n generalizing t with
    | zero =>
      intro q hq g
      have p := need q (h hq)
      cases q with
      | early | cover => exact False.elim p
      | later u ys =>
        change t ≤ u at g
        obtain ⟨_,k,_⟩ := p
        omega
      | last i => exact mem_inter.mpr ⟨hq,mem_image_of_mem _ (mem_univ _)⟩
    | succ n ih =>
      intro q hq g
      rw [pickups,mem_union]
      by_cases k : future (t+1) q
      · exact Or.inr (ih _ (by omega) q hq k)
      left
      cases q with
      | early | cover => exact False.elim g
      | last => exact False.elim (k trivial)
      | later u ys =>
        change t ≤ u at g
        change ¬ t+1 ≤ u at k
        have e : t=u := by omega
        subst u
        have p := need _ (h hq)
        rw [(decoded R t).2]
        exact mem_image.mpr ⟨ys,mem_filter.mpr ⟨(memWords _ _).mpr p.2.2,hq⟩,rfl⟩
  intro q hq
  apply take 8 36 rfl _ hq
  have p := need _ (h hq)
  cases q with
  | early | cover => exact False.elim p
  | later => exact p.1
  | last => trivial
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

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)

def directMargin (S : Finset Probe) (w : Path) (D : Finset Probe) :=
  12 - tally v ranks S w (decode D) (final D) 36 8 (fun _ => 0)

def swept (S : Finset Probe) (w : Path) (k : ℕ) :=
  ∑ D ∈ S.powerset,survive ranks S w c j D *
    ((-1:ℚ)^D.card * directMargin v ranks S w D ^ k)

variable [DecidableEq J] (j0 : J)

theorem margin (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (h : R ⊆ S) :
    Center.margin j0 v S w ranks R = directMargin v ranks S w R := by
  have p := total v ranks j0 tot w (decode R) (admissible h) (final R) (endOnly R)
  rwa [recovered need h] at p

theorem sweepEq (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    Center.sweep j0 v S w ranks c j k = swept v ranks c j S w k := by
  apply sum_congr rfl
  intro D hD
  rw [margin v ranks j0 tot w need (mem_powerset.mp hD)] <;> rfl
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

def tag : Probe → Probe
  | .later t _ => Probe.later t (List.replicate (45-t) false)
  | q => q

def canon (D : Finset Probe) := D.image tag

theorem tagNeed {q : Probe} (h : required q) : tag q ∈ Seam.Tree.full := by
  rw [fullNeed]
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    exact ⟨h.1,h.2.1,List.length_replicate ..⟩
  | last => trivial

variable {J : Type} (ranks : Ranks J)
theorem tagPrimary {u : StampKey w} (z : Pattern u.val) (j : J)
    {q : Probe} (h : required q) (p : q ∈ S) (f : future (stamp u) q) :
    q ∈ recorded w ranks S (some ⟨u,z⟩,j) ↔
      tag q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) := by
  obtain ⟨a,k,g⟩ := reportExist u z
  rw [←g,exactRecord k p,exactRecord k (tagNeed h)]
  cases q with
  | early | cover => exact False.elim h
  | last => rfl
  | later t ys =>
    change 36+u.val.1.val ≤ t at f
    rw [tag,beforeOrAfter g h.1 h.2.1 h.2.2,
      beforeOrAfter g h.1 h.2.1 (List.length_replicate ..)]
    simp [not_lt.mpr f]

theorem tagCenter (w : Path) (b : Center.Word) (c : PhysicalRanks.Column) (j : J)
    {q : Probe} (h : required q) (p : q ∈ S) :
    q ∈ Center.bright ranks S w b c j ↔ tag q ∈ Center.bright ranks Seam.Tree.full w b c j := by
  simp only [Center.bright,mem_filter,p,tagNeed h,true_and]
  apply exists_congr
  intro a
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  have k : (completePath a c).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),e]
  cases q with
  | early | cover => exact False.elim h
  | last => rfl
  | later t ys =>
    exact ⟨fun m => ⟨h.1,h.2.1,List.length_replicate ..,Or.inl (centerDirect ranks k m)⟩,
      fun m => ⟨h.1,h.2.1,h.2.2,Or.inl (centerDirect ranks k m)⟩⟩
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

theorem canonTest {A B : Finset Probe}
    (q : ∀ y ∈ Q,y ∈ A ↔ tag y ∈ B) :
    (∀ y ∈ Q,y ∉ A) ↔ (∀ y ∈ canon Q,y ∉ B) := by
  rw [canon,forall_mem_image]
  exact forall_congr' fun y => forall_congr' fun h => not_congr (q y h)

theorem monoUse (need : ∀ q ∈ S,required q) (sub : Q ⊆ S)
    (h : ∀ q ∈ Q,future (stamp u) q) :
    Center.occupancy v S w ranks Q u =
      Center.occupancy v Seam.Tree.full w ranks (canon Q) u := by
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro j _
  have k := canonTest (Q:=Q) (fun q hq => tagPrimary (w:=w) (u:=u) ranks z j
    (need q (sub hq)) (sub hq) (h q hq))
  simp only [k]

theorem primaryEq (need : ∀ q ∈ S,required q) (sub : Q ⊆ S)
    (h : ∀ q ∈ Q,future t q) :
    pairBill v ranks S w t U Q =
      pairBill v ranks Seam.Tree.full w t U (canon Q) := by
  apply sum_congr rfl
  intro u hu
  have p : ∀ q ∈ Q,future (stamp u) q := by rw [(mem_filter.mp hu).2];exact h
  rw [billed,billed,monoUse v ranks need sub p]

omit [Fintype J] in
theorem surviveEq {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (need : ∀ q ∈ S,required q) (sub : Q ⊆ S) :
    survive ranks S w c j Q = survive ranks Seam.Tree.full w c j (canon Q) := by
  apply prod_congr rfl
  intro i _
  refine congrArg (fun z : Finset Center.Word => (z.card:ℚ)) ?_
  ext b
  simp only [Center.silentWords,mem_filter]
  exact and_congr_right fun _ =>
    canonTest fun q hq => tagCenter ranks w b _ _ (need q (sub hq)) (sub hq)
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

def badge (t : ℕ) (b : Bool) : Finset Probe :=
  if b then {Probe.later t (List.replicate (45-t) false)} else ∅

def mask (B : Finset Probe) (g : ℕ → Bool) (t : ℕ) : ℕ → Finset Probe
  | 0 => B
  | n+1 => badge t (g t) ∪ mask B g (t+1) n

theorem canonTree (t : ℕ) (x : Leaves) :
    canon (Seam.Tree.family t (Seam.Tree.paths x)) = badge t (wire x).1 := by
  ext q
  by_cases h : (wire x).1=true
  · obtain ⟨y,hy⟩ := (Seam.Tree.live x).mp h
    simp only [canon,Seam.Tree.family,image_image,Function.comp_apply,tag,badge,h,if_true,mem_singleton]
    constructor
    · rintro hq
      obtain ⟨ys,_,rfl⟩ := mem_image.mp hq
      rfl
    rintro rfl
    exact mem_image.mpr ⟨y,hy,rfl⟩
  have e : Seam.Tree.paths x = ∅ := not_nonempty_iff_eq_empty.mp (mt (Seam.Tree.live x).mpr h)
  simp [canon,Seam.Tree.family,e,badge,h]

theorem guardCanon (h : ∀ q ∈ R,∀ k,future k q) :
    canon R=R := by
  have e (q : Probe) (hq : q ∈ R) : tag q=q := by
    cases q with
    | early | cover | last => rfl
    | later s ys =>
      have k : s+1 ≤ s := h _ hq (s+1)
      omega
  rw [canon]
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [e _ hp]
    exact hp
  exact fun hq => mem_image.mpr ⟨q,hq,e q hq⟩

theorem allMasks (X : ℕ → Leaves) (t n : ℕ) (h : ∀ q ∈ R,∀ k,future k q)
    :
    canon (pickups X R t n)=mask R (fun i => (wire (X i)).1) t n := by
  induction n generalizing t with
  | zero => exact guardCanon h
  | succ n ih =>
    have add (Y Z : Finset Probe) : canon (Y ∪ Z) = canon Y ∪ canon Z := image_union ..
    rw [pickups,mask,add,canonTree,ih]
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

abbrev Label := Bool × (Bool → Bool)
def flags (U : Span) (X : Leaves) : Label :=
  ((wire X).1,fun b => decide (U b=0))
def unpack (p : Label) : Span := fun b => if p.2 b then 0 else 1

theorem reset (U : Span) (X : Leaves) (x y : Site) :
    flagged (unpack (flags U X)) x 0 y ↔ flagged U x 0 y := by
  apply exists_congr
  intro b
  by_cases e : U b=0
  · simp [flags,unpack,e]
  simp [flags,unpack,e,Nat.pos_of_ne_zero e]

theorem primaryFlags (w : Path) (t : ℕ) (U : Span) (X : Leaves) (Q : Finset Probe) :
    pairBill v ranks S w t U Q =
      pairBill v ranks S w t (unpack (flags U X)) Q := by
  apply sum_congr rfl
  intro u hu
  have e := (mem_filter.mp hu).2
  rw [billed,billed,e,Nat.sub_self,reset]

def tags (B : Finset Probe) (t : ℕ) : List Label → Finset Probe
  | [] => B
  | p::L => badge t p.1 ∪ tags B (t+1) L

structure Message where
  program : List Label
  last : Span
  count : ℕ

def compile (w : Path) (X : ℕ → Leaves) : ℕ → ℕ → Span → Message
  | t,0,U => ⟨[],U,0⟩
  | t,n+1,U =>
    let d := compile w X (t+1) n (updateSpan U (w.dir t) (X t))
    ⟨flags U (X t) :: d.program,d.last,d.count + blocked (X t) + lost U (w.dir t) (X t)⟩

theorem tagEq (w : Path) (X : ℕ → Leaves) (B : Finset Probe)
    (t n : ℕ) (U : Span) :
    tags B t (compile w X t n U).program = mask B (fun i => (wire (X i)).1) t n := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih => simp only [compile,tags,mask,ih,flags]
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

def readOut (w : Path) (B : Finset Probe) (V : Span) : ℕ → List Label → ℚ
  | t,[] => panel v ranks Seam.Tree.full w t V B
  | t,p::L =>
    pairBill v ranks Seam.Tree.full w t (unpack p) (tags B t (p::L)) +
      readOut w B V (t+1) L

theorem guardEq (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S)
    (h : ∀ q ∈ R,∀ k,future k q) :
    panel v ranks S w t U R = panel v ranks Seam.Tree.full w t U R := by
  apply sum_congr rfl
  intro u _
  rw [billed,billed,monoUse v ranks need sub (fun q hq => h q hq (stamp u)),guardCanon h]

theorem compiled (w : Path) (need : ∀ q ∈ S,required q) (X : ℕ → Leaves)
    (B : Finset Probe) (base : ∀ q ∈ B,∀ k,future k q) (U : Span)
    (sub : pickups X B t n ⊆ S) :
    let d := compile w X t n U
    tally v ranks S w X B t n U = readOut v ranks w B d.last t d.program + d.count := by
  induction n generalizing t U with
  | zero =>
    simp only [tally,compile,readOut,Nat.cast_zero,add_zero]
    exact guardEq v ranks w need sub base
  | succ n ih =>
    have current := primaryEq (w:=w) (U:=U) v ranks need sub (recent X B t (n+1) base)
    have both := current.trans (primaryFlags v ranks w t U (X t) _)
    rw [allMasks X t (n+1) base,←tagEq w X B t (n+1) U] at both
    have tail : pickups X B (t+1) n ⊆ S := fun _ g =>
      sub (by rw [pickups];exact mem_union_right _ g)
    have h := ih (t:=t+1) (updateSpan U (w.dir t) (X t)) tail
    simp only [compile] at both h
    simp only [compile,tally,readOut,both,h,Nat.cast_add]
    ring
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

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)

abbrev Key := Message × Finset Probe
def ticket (w : Path) (D : Finset Probe) : Key :=
  (compile w (decode D) 36 8 (fun _ => 0), final D)
def continuation (w : Path) (e : Key) :=
  12 - (readOut v ranks w e.2 e.1.last 36 e.1.program + e.1.count)
def silent (w : Path) (e : Key) :=
  survive ranks Seam.Tree.full w c j (tags e.2 36 e.1.program)

theorem silentEq (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S) :
    survive ranks S w c j R = silent ranks c j w (ticket w R) := by
  rw [surviveEq ranks c j need sub,silent,ticket]
  have h := allMasks (decode R) 36 8 (endOnly R)
  rw [recovered need sub] at h
  rw [h,tagEq]

theorem continued (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S) :
    directMargin v ranks S w R = continuation v ranks w (ticket w R) := by
  have k := compiled (t:=36) (n:=8) v ranks w need (decode R) (final R)
    (endOnly R) (fun _ => 0) ((onlyMembers R 36 8).trans sub)
  exact congrArg (fun z : ℚ => 12-z) k

def value (w : Path) (k : ℕ) (e : Key) :=
  silent ranks c j w e * continuation v ranks w e ^ k

theorem evaluated (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    swept v ranks c j S w k = ∑ D ∈ S.powerset,(-1:ℚ)^D.card *
      value v ranks c j w k (ticket w D) := by
  apply sum_congr rfl
  intro D h
  rw [silentEq ranks c j w need (mem_powerset.mp h),
    continued v ranks w need (mem_powerset.mp h),value,mul_left_comm]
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

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)


def census (w : Path) (S : Finset Probe) := S.powerset.image (ticket w)

def weight (w : Path) (S : Finset Probe) (e : Key) : ℚ :=
  ∑ D ∈ S.powerset with ticket w D = e, (-1:ℚ)^D.card

def grouped (S : Finset Probe) (w : Path) (k : ℕ) :=
  ∑ e ∈ census w S,weight w S e * value v ranks c j w k e

variable [DecidableEq J] (j0 : J)

theorem reduce (tot : ∑ i,v i=1) (w : Path) (need : ∀ q ∈ S,required q) (k : ℕ) :
    Center.sweep j0 v S w ranks c j k = grouped v ranks c j S w k := by
  rw [sweepEq v ranks c j j0 tot w need,evaluated v ranks c j w need,
    ←sum_fiberwise_of_maps_to (show ∀ x ∈ S.powerset,ticket w x ∈ census w S from
      fun x h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro e _
  rw [weight,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ)

include j0 in
theorem ticketPrice (S : Finset Probe) (need : ∀ q ∈ S,required q)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → (∑ t,m t * total (C t) * Rim.grouped v (ranks t)
      (c t) (j t) S (target t) k) ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Signed.mix A upper 0 := by
  apply physical j0 v S need
    tot low m pos target ranks c j C L bound special A commonRates rates upper
  intro k hk
  rw [reduceDiff]
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (cap k hk)
  rw [Rim.reduce v (ranks t) (c t) (j t) j0 tot (target t) need]
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
