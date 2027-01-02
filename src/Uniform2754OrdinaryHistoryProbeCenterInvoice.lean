import Uniform2754OrdinaryHistoryProbeSignedBlendInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
section
section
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
end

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
end

section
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
end

section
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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
