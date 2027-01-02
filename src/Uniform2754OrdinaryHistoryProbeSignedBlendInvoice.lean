import Uniform2754OrdinaryHistoryProbeSignedOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable {I : Type} (A : Finset I) (v : I → ℚ)
def merge (p : I → X → ℚ) (x : X) := ∑ i ∈ A,v i * p i x
theorem mergeMass (p : I → X → ℚ) :
    (∑ x,merge A v p x) = ∑ i ∈ A,v i * ∑ x,p i x := by
  simp only [merge,mul_sum]
  rw [sum_comm]

theorem mergeLift {p q : I → X → ℚ} (low : ∀ i ∈ A,0 ≤ v i)
    (e : ∀ i ∈ A,Lift d (p i) (q i)) :
    Lift d (merge A v p) (merge A v q) := by
  constructor
  · intro x
    exact sum_nonneg fun i hi => mul_nonneg (low i hi) ((e i hi).1 x)
  rw [mergeMass,mergeMass]
  exact ⟨sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (e i hi).2.1 (low i hi),
    fun x h => sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((e i hi).2.2 x h) (low i hi)⟩

variable [DecidableEq X]

theorem mergeAdjust (b : X → ℚ) (a : I → ℚ × ℚ) :
    merge A v (fun i => adjust d b (a i)) =
    adjust d b (∑ i ∈ A,v i*(a i).1,∑ i ∈ A,v i*(a i).2) := by
  funext x
  by_cases h : x=d <;> simp [merge,adjust,h,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem mergeEval (p : I → X → ℚ) (L : List (X → ℚ)) (S : Finset B) :
    eval hit (merge A v p :: L) S = ∑ i ∈ A,v i * eval hit (p i :: L) S := by
  simp only [eval,merge,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
#print axioms mergeLift
#print axioms mergeAdjust
#print axioms mergeEval
end Signed
end

section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

structure Blend {X : Type} (I : Type) (p : X → Path) (w : Path) where
  choices : Finset I
  pay : I → ℚ
  low : ∀ i ∈ choices,0 ≤ pay i
  row : I → Account p w

namespace Blend
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)

def source (a : Blend I p w) : Leaf w J → ℚ :=
  Signed.merge a.choices a.pay (fun i => (a.row i).source j0 v)
def M (a : Blend I p w) : ℚ := ∑ i ∈ a.choices,a.pay i * (a.row i).M
def b (a : Blend I p w) : ℚ := ∑ i ∈ a.choices,a.pay i * (a.row i).A true
def price (a : Blend I p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (table (entire w) 1033 a.M a.b)
def fees (a : Blend I p w) : ℚ × ℚ := (a.M-12*a.b,a.b)

theorem positive (a : Blend I p w) : 0 ≤ a.b :=
  sum_nonneg fun i hi => mul_nonneg (a.low i hi) ((a.row i).law.base.low true)

theorem adjustPrice (a : Blend I p w) :
    a.price j0 v = Signed.adjust (none,j0) (delta j0 v w) (fees a) := by
  funext x
  rcases x with ⟨_|x,j⟩
  · by_cases e : j=j0
    · subst j
      simp only [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
        Signed.adjust,delta,homogeneous,fees,if_true]
      ring
    simp [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
      Signed.adjust,delta,homogeneous,fees,e]
  simp [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
    Signed.adjust,delta,homogeneous,fees]
  ring


theorem priceEq (a : Blend I p w) :
    price j0 v a = Signed.merge a.choices a.pay (fun i => (a.row i).price j0 v) := by
  simp_rw [Seam.adjustPrice j0 v,adjustPrice j0 v]
  rw [Signed.mergeAdjust]
  congr 1
  refine Prod.ext ?_ rfl
  simp only [fees,weights,M,b,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem lift (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j) (a : Blend I p w) :
    Signed.Lift (none,j0) (a.source j0 v) (a.price j0 v) := by
  rw [priceEq]
  exact Signed.mergeLift (none,j0) a.choices a.pay a.low
    (fun i _ => (a.row i).lift j0 v tot low)
#print axioms lift
end Blend
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
def reserved : List (Blend I p w) → Prop
  | [] => True
  | a::L => (32+6*((L.length+1:ℕ):ℚ))*a.b ≤ a.M ∧ reserved L

variable {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
  (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
  (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)

include tot low
theorem lifts (L : List (Blend I p w)) :
    List.Forall₂ (Signed.Lift (none,j0)) (L.map (source j0 v)) (L.map (price j0 v)) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a L ih => exact List.Forall₂.cons (a.lift j0 v tot low) ih

include ok sub
theorem enough (L : List (Blend I p w)) (bound : reserved L) :
    Signed.Ready fire (none,j0) 1 (L.map (price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    exact ⟨Signed.Good.tagged hit none j0 v tot low
      (signedOK ok (a.positive) bound.1) (scope ok).dark sub, ih bound.2⟩

theorem guardedPrice (L : List (Blend I p w)) (bound : reserved L)
    (special : Blend I p w) (S : Finset Probe) :
    Signed.eval fire ((special::L).map (source j0 v)) S ≤
    Signed.eval fire ((special::L).map (price j0 v)) S := by
  have dark : fire (none,j0) = ∅ :=
    subset_empty.mp ((sub none j0).trans (scope ok).dark.le)
  exact Signed.special fire (none,j0) dark (lifts j0 v tot low L)
    (enough j0 v tot low ok sub L bound) (special.lift j0 v tot low) S
omit tot low ok sub in
theorem transform (hit : Leaf w J → Finset Probe) (dark : hit (none,j0)=∅) (S : Finset Probe) (L : List (Blend I p w)) :
    Signed.eval hit (L.map (price j0 v)) S =
      Signed.mix (L.map fees) (diff (moment j0 v hit S)) 0 := by
  have price : L.map (price j0 v) =
      (L.map fees).map (Signed.adjust (none,j0) (delta j0 v w)) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => adjustPrice j0 v a
  have h (i : ℕ) : Signed.eval hit (List.replicate i (delta j0 v w)) S =
      diff (moment j0 v hit S) i := by
    have eq := Signed.collect hit (none,j0) dark (homogeneous j0 v w)
        (List.replicate i (-2036,2048)) S
    rw [List.map_replicate] at eq
    exact eq
  rw [price,Signed.collect hit (none,j0) dark]
  simp_rw [h]
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable (r : Ranks J) (S : Finset Probe)
def realPrice : List (Blend I p w) → Finset Probe → ℚ
  | [],U => if U=∅ then 1 else 0
  | a::L,U =>
    ∑ i ∈ a.choices,a.pay i * ∑ z ∈ (a.row i).pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * realPrice L (U \ fired r S w (p z.1) z.2 j))/1020

theorem actualEval (tot : ∑ j,v j=1) (L : List (Blend I p w)) (U : Finset Probe) :
    realPrice v r S L U = Signed.eval (recorded w r S) (L.map (source j0 v)) U := by
  induction L generalizing U with
  | nil => rfl
  | cons a L ih =>
    let g := fun x => Signed.eval (recorded w r S) (L.map (source j0 v))
      (U \ recorded w r S x)
    have dark (j : J) : g (none,j)=g (none,j0) := by
      have f (i : J) : recorded w r S (none,i) = ∅ :=
        subset_empty.mp ((recordsIn w r S none i).trans (scope (recordsFit w S)).dark.le)
      simp [g,f]
    rw [realPrice,List.map_cons,source,Signed.mergeEval]
    apply sum_congr rfl
    intro i _
    congr 1
    rw [Signed.eval,sourceEval j0 v tot g dark (a.row i)]
    apply sum_congr rfl
    intro z hz
    have miss : (p z.1).site 36 ≠ w.site 36 :=
      fun e => Bool.noConfusion (((a.row i).law.base.start _ (mem_product.mp hz).1).mp e)
    simp only [g,firedEq r S _ miss,ih]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable (r : Ranks J) (S : Finset Probe)
theorem invoice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Blend I p w)) (bound : reserved L)
    (special : Blend I p w) (U : Finset Probe) :
    realPrice v r S (special::L) U ≤
    Signed.mix ((special::L).map fees)
      (diff (moment j0 v (recorded w r S) U)) 0 := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  rw [actualEval j0 v r S tot,←transform j0 v (recorded w r S) dark U (special::L)]
  exact guardedPrice j0 v tot low (recordsFit w S) (recordsIn w r S) L bound special U

variable {T : Type} [Fintype T]
theorem pooledInvoice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,reserved (L t))
    (special : ∀ t,Blend I p (target t)) (U : T → Finset Probe)
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ A.length → diff (fun i => ∑ t,m t *
      moment j0 v (recorded (target t) (ranks t) S) (U t) i) j ≤ upper j) :
    (∑ t,m t * realPrice v (ranks t) S (special t :: L t) (U t)) ≤ Signed.mix A upper 0 := by
  apply averagePrice A rates m pos _ (fun t => moment j0 v
      (recorded (target t) (ranks t) S) (U t)) _ upper cap
  intro t
  rw [←commonRates t]
  exact invoice j0 v (ranks t) S tot low (L t) (bound t) (special t) (U t)
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
