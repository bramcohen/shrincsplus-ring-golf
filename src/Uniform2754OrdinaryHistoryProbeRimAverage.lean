import Uniform2754OrdinaryHistoryProbeRimCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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
#print axioms ticketPrice
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
section
section
section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}


def join (a b : Message) : Message :=
  ⟨a.program ++ b.program,b.last,a.count+b.count⟩

theorem concat (w : Path) (X : ℕ → Leaves) (t n m : ℕ) (U : Span) :
    compile w X t (n+m) U =
      join (compile w X t n U) (compile w X (t+n) m (compile w X t n U).last) := by
  induction n generalizing t U with
  | zero => simp [compile,join]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [compile,ih]
    simp only [join,List.cons_append]
    rw [show t+1+n=t+(n+1) by omega]
    congr 1
    omega

theorem same (w : Path) (t n : ℕ) (U : Span)
    (h : ∀ i,t ≤ i → i < t+n → ∀ ys,Probe.later i ys ∈ S ↔ Probe.later i ys ∈ R) :
    compile w (decode S) t n U = compile w (decode R) t n U := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih =>
    have hp : seen S t = seen R t := by
      ext ys
      simp only [seen,mem_filter,h t le_rfl (by omega)]
    have he : decode S t = decode R t := by
      let f := fun z : {d : Finset (List Bool) // d ⊆ Seam.Tree.words (45-t)} =>
        (existsTree z.property).choose
      apply congrArg f (show (⟨seen S t,filter_subset _ _⟩ : {d // d ⊆ Seam.Tree.words (45-t)}) =
        ⟨seen R t,filter_subset _ _⟩ from Subtype.ext hp)
    simp only [compile,he,
      ih (t+1) _ (fun i a b => h i (by omega) (by omega))]
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}



def before (S : Finset Probe) (m : ℕ) := S.filter fun q => ¬future m q
def after (S : Finset Probe) (m : ℕ) := S.filter fun q => future m q

theorem partition (S : Finset Probe) (m : ℕ) :
    before S m ∪ after S m = S ∧ Disjoint (before S m) (after S m) := by
  constructor
  · ext q
    simp only [before,after,mem_union,mem_filter]
    tauto
  rw [disjoint_left]
  exact fun q h k => (mem_filter.mp h).2 (mem_filter.mp k).2

def half (w : Path) (t : ℕ) (U : Span) (D : Finset Probe) :=
  compile w (decode D) t 4 U

def finish (w : Path) (a : Message) (Z : Finset Probe) : Key :=
  (join a (half w 40 a.last Z), final Z)

theorem cut (w : Path) {Y Z : Finset Probe} (p : Y ⊆ before S 40) (q : Z ⊆ after S 40) :
    ticket w (Y ∪ Z) = finish w (half w 36 (fun _ => 0) Y) Z := by
  have r : final (Y ∪ Z) = final Z := by
    ext x
    rw [final,final,mem_inter,mem_inter,mem_union]
    constructor
    · rintro ⟨h|h,g⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp g
        exact False.elim ((mem_filter.mp (p h)).2 trivial)
      exact ⟨h,g⟩
    exact fun h => ⟨Or.inr h.1,h.2⟩
  have a : compile w (decode (Y ∪ Z)) 36 4 (fun _ => 0) = half w 36 (fun _ => 0) Y := by
    apply same
    intro i _ u ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_right fun g => (Nat.not_le_of_lt u) (mem_filter.mp (q g)).2,Or.inl⟩
  unfold ticket
  rw [show 8=4+4 by rfl,concat,r,a]
  have b (V : Span) : compile w (decode (Y ∪ Z)) (36+4) 4 V = half w 40 V Z := by
    apply same
    intro i u _ ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_left fun g => (mem_filter.mp (p g)).2 u,Or.inr⟩
  rw [b]
  rfl
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}



def sumBy {A : Type} [DecidableEq A] (S : Finset Probe) (f : Finset Probe → A) (g : A → ℚ) :=
  ∑ a ∈ S.powerset.image f,
    (∑ d ∈ S.powerset with f d = a,(-1:ℚ)^d.card) * g a

theorem bucket {A : Type} [DecidableEq A] (S : Finset Probe) (f : Finset Probe → A) (g : A → ℚ) :
    (∑ d ∈ S.powerset,(-1:ℚ)^d.card * g (f d)) = sumBy S f g := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ S.powerset,f x ∈ S.powerset.image f from
      fun x h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro e _
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

local instance : DecidableEq Message := Classical.typeDecidableEq Message

def paired (w : Path) (S : Finset Probe) (g : Key → ℚ) :=
  sumBy (before S 40) (half w 36 (fun _ => 0)) fun a =>
    sumBy (after S 40) (fun Z => (half w 40 a.last Z,final Z)) fun e =>
      g (join a e.1,e.2)

theorem pairs (w : Path) (S : Finset Probe) (g : Key → ℚ) :
    (∑ d ∈ S.powerset,(-1:ℚ)^d.card * g (ticket w d)) = paired w S g := by
  have h := parts _ _ (partition S 40).2 (fun d => g (ticket w d))
  rw [(partition S 40).1] at h
  rw [h,paired,←bucket]
  apply sum_congr rfl
  intro Y hY
  rw [←bucket]
  congr 1
  apply sum_congr rfl
  intro Z hZ
  rw [cut w (mem_powerset.mp hY) (mem_powerset.mp hZ)]
  rfl
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)


def rateValue (r : ℚ) (w : Path) (k : ℕ) (e : Key) :=
  silent ranks c j w e * (1-12*r+r*continuation v ranks w e)^k

variable [DecidableEq J] (j0 : J)

theorem avoidRate (r : ℚ) (w : Path) (Q : Finset Probe) (k : ℕ) :
    Signed.mix (List.replicate k (1-2048*r,2048*r))
      (moment j0 v (recorded w ranks S) Q) 0 =
    ∑ U ∈ Q.powerset,(-1:ℚ)^U.card * (1-12*r+r*Center.margin j0 v S w ranks U)^k := by
  have dark : recorded w ranks S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w ranks S none j0).trans (scope (recordsFit w S)).dark.le)
  have h := Signed.collect (recorded w ranks S) (none,j0) dark (homogeneous j0 v w)
    (List.replicate k (1-2048*r,2048*r)) Q
  rw [List.map_replicate,Signed.iid] at h
  simp only [adjustAvoid _ _ dark] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro U _
  unfold Center.margin
  ring
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)



variable [DecidableEq J] (j0 : J)
variable {X T : Type} [DecidableEq N] [Fintype T] {p : X → Path}

theorem rateEq (tot : ∑ i,v i=1) (r : ℚ)
    (m : T → ℚ) (target : T → Path) (rho : T → Ranks J)
    (cols : T → N → PhysicalRanks.Column) (js : T → N → J)
    (menu : T → Finset Probe) (need : ∀ t,∀ q ∈ menu t,required q)
    (C : ∀ t,N → Center.Row p (target t)) (k : ℕ) :
    Signed.mix (List.replicate k (1-2048*r,2048*r))
      (fun i => ∑ t,∑ b,m t * Center.total (C t) *
        moment j0 v (recorded (target t) (rho t) (menu t))
          (Center.rest (rho t) (menu t) (cols t) (js t) (target t) b) i) 0 =
      ∑ t,m t * Center.total (C t) * paired (target t) (menu t)
        (rateValue v (rho t) (cols t) (js t) r (target t) k) := by
  have h := mixSum (T:=T × (N → Center.Word)) (List.replicate k (1-2048*r,2048*r))
    (fun z => m z.1 * Center.total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (rho z.1) (menu z.1))
      (Center.rest (rho z.1) (menu z.1) (cols z.1) (js z.1) (target z.1) z.2)) 0
  simp only [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro t _
  rw [←mul_sum,←pairs]
  apply congrArg (fun u => m t * Center.total (C t) * u)
  simp_rw [avoidRate]
  rw [Center.centerSweep]
  apply sum_congr rfl
  intro D hD
  have h := mem_powerset.mp hD
  rw [margin v (rho t) j0 tot _ (need t) h,
    continued v (rho t) _ (need t) h,rateValue,←silentEq (rho t) (cols t) (js t) _ (need t) h,
    mul_left_comm]
  rfl
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
