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
section
section
section
section
section
section
section
section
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
end Signed
end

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
end Blend
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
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
end Blend
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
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
end Blend
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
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

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {c : PhysicalRanks.Column}
theorem sameDir (k : tailBits a 0=tailBits b 0) {t : ℕ} (lo : 36≤t) :
    (completePath a c).dir t = (completePath b c).dir t := by
  by_cases h : t<44
  · have eq := congrFun k (⟨t-36,by omega⟩ : Fin (8-0))
    simp only [tailBits,Nat.add_zero,Nat.add_sub_of_le lo] at eq
    simp only [completePath,if_pos h,eq]
  simp only [completePath,if_neg h]

theorem sameSite (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    {t : ℕ} (lo : 36≤t) :
    (completePath a c).site t = (completePath b c).site t := by
  induction lo with
  | refl => rw [unchangedSite _ _ (by decide : 36≤44),unchangedSite _ _ (by decide : 36≤44),e]
  | step h ih => rw [Path.follows,Path.follows,ih,sameDir k h]

theorem sameBranch (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    (ys : List Bool) {t : ℕ} (lo : 36≤t) (x : Site) :
    branchHit (unitTape (completePath a c)) () ys t x ↔
      branchHit (unitTape (completePath b c)) () ys t x := by
  induction ys generalizing t x with
  | nil => simp only [branchHit]
  | cons y ys ih =>
    rw [branchHit,branchHit,ih (show 36 ≤ t+1 by omega)]
    change Pair ((completePath a c).site t) _ ∨ _ ↔ Pair ((completePath b c).site t) _ ∨ _
    rw [sameSite e k lo]

theorem sameServes (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    {r : Ranks J} {j : J} {q : Probe}
    (h : serves w r (completePath a c) c j q) :
    serves w r (completePath b c) c j q := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    rw [serves] at h ⊢
    rw [endAt,sameSite e k (by decide : 36≤44),sameDir k (by decide : 36≤44),
      sameDir k (by decide : 36≤45)] at h
    exact h
  | later t ys =>
    obtain ⟨l,u,n,p⟩ := h
    refine ⟨l,u,n,?_⟩
    rcases p with (⟨_,p⟩|⟨_,p,q⟩)|p
    · exact Or.inl (Or.inl ⟨(),(sameSite (c:=c) e k (show 36 ≤ t+1 by omega)).symm.trans p⟩)
    · refine Or.inl (Or.inr ⟨(),?_,q⟩)
      change step ((completePath b c).site t) (!((completePath b c).dir t)) = Sibling w t
      rw [←sameSite e k l,←sameDir k l]
      exact p
    exact Or.inr ((sameBranch e k ys (by omega) _).mp p)
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

structure Row {X : Type} (p : X → Path) (w : Path) where
  pool : Finset X
  M : ℚ
  center : ∀ x ∈ pool,(p x).site 36=w.site 36
  cap : Reentry.Sparse p blank pool 36 M

abbrev Word := Fin 8 → Bool
variable (r : Ranks J) (S : Finset Probe)
def bright (w : Path) (b : Word) (c : PhysicalRanks.Column) (j : J) :=
  S.filter fun q => ∃ a : Path,a.site 36=w.site 36 ∧ tailBits a 0=b ∧
    serves w r (completePath a c) c j q

theorem brightEq {c : PhysicalRanks.Column} {j : J} (e : a.site 36=w.site 36) :
    fired r S w a c j = bright r S w (tailBits a 0) c j := by
  ext q
  simp only [fired,bright,mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ⟨a,e,rfl,h⟩,?_⟩
  rintro ⟨b,h,k,t⟩
  exact sameServes (h.trans e.symm) k t

theorem wordBound (a : Row p w) (b : Word) :
    ((a.pool.filter (fun x => tailBits (p x) 0=b)).card:ℚ) ≤ a.M / 256 := by
  rw [le_div_iff₀ (by norm_num)]
  have h := a.cap _ (filter_subset (fun x => tailBits (p x) 0=b) a.pool)
  rw [show (256:ℚ)=2^(44-36:ℕ) by norm_num]
  apply h
  intro x hx y hy
  refine ⟨rfl,?_⟩
  intro i li ui
  have e := congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (⟨i-36,by omega⟩ : Fin 8)
  simpa only [tailBits,Nat.add_zero,Nat.add_sub_of_le li] using e

theorem applyBound (a : Row p w) (f : Word → ℚ) (low : ∀ i,0 ≤ f i) :
    (∑ x ∈ a.pool,f (tailBits (p x) 0)) ≤ ∑ b,a.M / 256 * f b := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ a.pool,tailBits (p x) 0 ∈
    (univ : Finset Word) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wordBound a b) (low b))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2)
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Row p w)

def pool := Fintype.piFinset fun i => (L i).pool
def total := ∏ i,(L i).M / 256
def words (p : X → Path) (x : N → X) (i : N) : Word := tailBits (p (x i)) 0

theorem totalLow : 0 ≤ total L := by
  apply prod_nonneg
  intro i _
  exact div_nonneg ((Nat.cast_nonneg _).trans (sparseCount (L i).cap)) (by norm_num)

theorem fiber (b : N → Word) :
    (((pool L).filter fun x => words p x=b).card:ℚ) ≤ total L := by
  let V := fun i => (L i).pool.filter fun x => tailBits (p x) 0=b i
  have sub : ((pool L).filter fun x => words p x=b) ⊆ Fintype.piFinset V := by
    intro x hx
    obtain ⟨a,c⟩ := mem_filter.mp hx
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp a i,congrFun c i⟩
  have t : (((pool L).filter fun x => words p x=b).card:ℚ) ≤
      ((Fintype.piFinset V).card:ℚ) := by exact_mod_cast card_le_card sub
  rw [Fintype.card_piFinset,Nat.cast_prod] at t
  exact t.trans (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => wordBound (L i) (b i))

theorem productBound (f : (N → Word) → ℚ) (low : ∀ i,0 ≤ f i) :
    (∑ x ∈ pool L,f (words p x)) ≤ ∑ b,total L * f b := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ pool L,words p x ∈
    (univ : Finset (N → Word)) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber L b) (low b))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2)
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype J]
  (v : J → ℚ) (r : Ranks J) (S : Finset Probe)
  (c : N → PhysicalRanks.Column) (j : N → J)

def left (w : Path) (a : N → Path) :=
  S \ univ.biUnion (fun i => fired r S w (a i) (c i) (j i))
def rest (w : Path) (b : N → Word) :=
  S \ univ.biUnion (fun i => bright r S w (b i) (c i) (j i))

theorem reduce (C : N → Row p w) {x : N → X} (h : x ∈ pool C) :
    left r S c j w (p ∘ x) = rest r S c j w (words p x) := by
  unfold left rest
  congr 1
  apply biUnion_congr rfl
  intro i _
  exact brightEq r S ((C i).center _ (Fintype.mem_piFinset.mp h i))

theorem realLow (low : ∀ y,0 ≤ v y) (L : List (Blend I p w)) (U : Finset Probe) :
    0 ≤ Blend.realPrice v r S L U := by
  induction L generalizing U with
  | nil => simp only [Blend.realPrice];split <;> norm_num
  | cons a L ih =>
    rw [Blend.realPrice]
    exact sum_nonneg fun i hi => mul_nonneg (a.low i hi) (sum_nonneg fun _ _ =>
      div_nonneg (sum_nonneg fun y _ => mul_nonneg (low y) (ih _)) (by norm_num))

theorem charge (low : ∀ y,0 ≤ v y) (C : N → Row p w) (L : List (Blend I p w)) :
    (∑ x ∈ pool C,Blend.realPrice v r S L (left r S c j w (p ∘ x))) ≤
      ∑ b,total C * Blend.realPrice v r S L (rest r S c j w b) := by
  refine le_trans ?_ (productBound C
    (fun b => Blend.realPrice v r S L (rest r S c j w b)) fun _ => realLow v r S low L _)
  exact le_of_eq (sum_congr rfl fun x hx => congrArg (Blend.realPrice v r S L) (reduce r S c j C hx))

end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

theorem invoice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i) k ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.realPrice v (ranks t) S (special t :: L t)
      (left (ranks t) S (c t) (j t) (target t) (p ∘ x))) ≤ Signed.mix A upper 0 := by
  have h := Blend.pooledInvoice (T:=T × (N → Word)) j0 v S tot low
    (fun z => m z.1 * total (C z.1)) (fun z => mul_nonneg (pos z.1) (totalLow (C z.1)))
    (fun z => target z.1) (fun z => ranks z.1) (fun z => L z.1) (fun z => bound z.1)
    (fun z => special z.1)
    (fun z => rest (ranks z.1) S (c z.1) (j z.1) (target z.1) z.2)
    A (fun z => commonRates z.1) rates upper
    (fun k hk => by simp only [Fintype.sum_prod_type];exact cap k hk)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  apply sum_le_sum
  intro t _
  apply le_trans (mul_le_mul_of_nonneg_left
    (charge v (ranks t) S (c t) (j t) low (C t) (special t :: L t)) (pos t))
  simp only [mul_sum,mul_assoc,le_refl]
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {H J : Type} (r : Ranks J) (a : H → Path) (c : H → PhysicalRanks.Column)
  (j : H → J) (w : Path)
def tapesOf : Tapes H := ⟨fun i => (a i).site,fun i => (a i).dir,fun i => (a i).follows⟩
def required : Probe → Prop
  | .later t ys => 36≤t ∧ t<44 ∧ ys.length=45-t
  | .last _ => True
  | _ => False

def terminal :=
  (∀ t,36≤t → t<44 → Valid (tapesOf a) w (r.helper ∘ j) r.goal t) ∧
  Guard (fun i => endAt (a i) (r.column (c i))) (endAt w r.last)

theorem oneBranch (i : H) (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (unitTape (a i)) () ys t x ↔ branchHit (tapesOf a) i ys t x := by
  induction ys generalizing t x with
  | nil => simp [branchHit]
  | cons b ys ih => rw [branchHit,branchHit,ih];rfl

theorem suppliesAll (h : terminal r a c j w) :
    ∀ q,required q → ∃ i,serves w r (a i) (c i) (j i) q := by
  intro q hq
  cases q with
  | early | cover => exact False.elim hq
  | last i => exact (Masks.splitGuard _ _).mp h.2 i
  | later t ys =>
    obtain ⟨lo,hi,len⟩ := hq
    rcases h.1 t lo hi with e|⟨i,f,g⟩
    · rw [show 45-t=44-t+1 by omega,branchAll] at e
      obtain ⟨i,d⟩ := e ys (by omega)
      exact ⟨i,lo,hi,len,Or.inr ((oneBranch a i ys _ _).mpr d)⟩
    exact ⟨i,lo,hi,len,Or.inl (Or.inr ⟨(),f,g⟩)⟩
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
