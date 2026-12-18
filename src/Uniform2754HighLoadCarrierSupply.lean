import Uniform2754HighLoadCarrierAccept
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

/-! The supply tables `Φ d` behind `Supplies`, reduced to one bound on bins.

At the carrier, `g`, `q`, `f` and the policies `M` are free arguments of `paidRolled`,
`paidMenu`, `paidSupply`, `paidAbove` and `paidLedger`, and no caller fixes them. The reduction
below holds for every choice; only the open bound `BinBound` depends on them.

* Sources. A live census is `census u.next` for a valid leg `u`, so its load is at most `n`.
  `censusesUpTo n` lists every census with all fields at most `n`.
* Shapes. The block of a bin is `Body.stat`: its first five fields are counts over the `n`
  lanes and `returns` is the size of a set of lanes, so every field is at most `n`
  (`binShape`). `shapesUpTo n` lists every valid shape with fields at most `n`.
* Masses. A live strip is the strip of an available bin, and its block depends only on the bin
  (`anonBlock`). So `Supplies` follows from a bound `B p σ` on the total block mass of available
  bins with census `p`, shape `σ` and pairwise distinct strips (`BinBound`). This bound is the
  physical content and stays open.

`suppliesOf` proves `Supplies (n:=n) g q f d M (binTable n B)` from `BinBound`, and `paidBins`
is `paidSupply` with that table. -/

namespace Coins.Account.CarrierSupply
open Rolling Colors CarrierPaid CarrierRolled CarrierAccept Wide.Repair.Hybrid

variable {n : ℕ}

/-! ### Sources -/

/-- Every census with all five fields at most `n`. -/
def censusesUpTo (n : ℕ) : List Census :=
  (List.range (n+1)).flatMap fun c => (List.range (n+1)).flatMap fun a =>
    (List.range (n+1)).flatMap fun b => (List.range (n+1)).flatMap fun x =>
      (List.range (n+1)).map fun y => (⟨c,a,b,x,y⟩ : Census)

theorem memCensuses {p : Census} (h : p.load ≤ n) : p ∈ censusesUpTo n := by
  obtain ⟨c,a,b,x,y⟩ := p
  unfold Census.load at h
  simp only at h
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩

theorem takeBitLe (k : Prop) [Decidable k] : takeBit k ≤ 1 := by
  unfold takeBit
  split <;> omega

theorem sumLe {f : Fin n → ℕ} (h : ∀ i,f i ≤ 1) : ∑ i,f i ≤ n := by
  have e := Finset.sum_le_card_nsmul (univ : Finset (Fin n)) f 1 (fun i _ => h i)
  simpa using e

theorem loadLe (p : Lanes n) : (census p).load ≤ n := by
  unfold Census.load census
  have h := Finset.sum_le_card_nsmul (univ : Finset (Fin n))
    (fun i => takeBit (p i=.centered)+takeBit (p i=.a)+takeBit (p i=.b)+takeBit (p i=.c)+
      takeBit (p i=.d)) 1 (fun i _ => by cases p i <;> simp [takeBit])
  simpa [Finset.sum_add_distrib] using h

/-! ### Shapes -/

/-- The block of the strip of a bin; it does not depend on the lane labeling. -/
def binBlock (g d : ℕ) (b : Bin n) : Rolling.Block :=
  (anon (fun _ => Lane.none) (chart g d b)).strip.block

theorem anonBlock (g d : ℕ) (z : Lanes n) (b : Bin n) :
    (anon z (chart g d b)).strip.block = binBlock g d b := rfl

def shapeBounded (n : ℕ) (σ : CarrierAccept.Shape) : Prop :=
  σ.1 ≤ n ∧ σ.2.1 ≤ n ∧ σ.2.2.1 ≤ n ∧ σ.2.2.2.1 ≤ n ∧ σ.2.2.2.2.1 ≤ n ∧ σ.2.2.2.2.2 ≤ n

def shapeValid (σ : CarrierAccept.Shape) : Prop :=
  σ.2.2.1 ≤ σ.1+σ.2.1 ∧ σ.2.2.2.2.1 ≤ σ.2.2.2.1 ∧ σ.2.2.2.2.2 ≤ σ.2.2.2.1

theorem binShape (g d : ℕ) (b : Bin n) : shapeBounded n (shapeOf (binBlock g d b)) := by
  dsimp only [shapeBounded,shapeOf,binBlock,anon,chart,Colors.Strip.block,Body.stat,summarize]
  refine ⟨sumLe fun i => takeBitLe _,sumLe fun i => takeBitLe _,sumLe fun i => takeBitLe _,
    sumLe fun i => takeBitLe _,sumLe fun i => takeBitLe _,?_⟩
  exact (Finset.card_le_univ b.M).trans_eq (Fintype.card_fin n)

/-- Every valid shape with all six fields at most `n`. -/
def shapesUpTo (n : ℕ) : List CarrierAccept.Shape :=
  ((List.range (n+1)).flatMap fun k => (List.range (n+1)).flatMap fun f =>
    (List.range (n+1)).flatMap fun s => (List.range (n+1)).flatMap fun m =>
      (List.range (n+1)).flatMap fun e => (List.range (n+1)).map fun r =>
        ((k,f,s,m,e,r) : CarrierAccept.Shape)).filter fun σ => decide (shapeValid σ)

theorem memShapes {σ : CarrierAccept.Shape} (h : shapeBounded n σ) (v : shapeValid σ) : σ ∈ shapesUpTo n := by
  obtain ⟨k,f,s,m,e,r⟩ := σ
  dsimp only [shapeBounded] at h
  obtain ⟨hk,hf,hs,hm,he,hr⟩ := h
  refine List.mem_filter.mpr ⟨?_,decide_eq_true v⟩
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩

theorem shapesValid {σ : CarrierAccept.Shape} (h : σ ∈ shapesUpTo n) : shapeValid σ :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-! ### The open physical bound and the table -/

/-- **Physical part (open).** At date `d`, for every lane labeling `z`, the available bins with
census `p`, shape `σ` and pairwise distinct strips carry total block mass at most `B p σ`. -/
def BinBound (g q f d : ℕ) (M : Policies) (B : Census → CarrierAccept.Shape → ℚ) : Prop :=
  ∀ z : Lanes n,∀ p : Census,∀ σ : CarrierAccept.Shape,∀ V : Finset (Bin n),
    (∀ b∈V,b.available g q f d M z ∧ b.P=p ∧ shapeOf (binBlock g d b)=σ) →
    Set.InjOn (fun b => (anon z (chart g d b)).strip) V →
    (∑ b∈V,massOf (binBlock g d b)) ≤ B p σ

/-- The supply table of a bound `B`: all censuses and valid shapes up to `n`, with mass
`max (B p σ) 0`. -/
def binTable (n : ℕ) (B : Census → CarrierAccept.Shape → ℚ) : Supply where
  source := censusesUpTo n
  rows p := (shapesUpTo n).map fun σ => (σ,max (B p σ) 0)
  valid := by
    intro p _ r hr
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
    have v := shapesValid hσ
    exact ⟨⟨v.1,v.2.1,v.2.2,zero_le_one,zero_le_one⟩,le_max_right _ _⟩

theorem rowMassNN {rs : List (CarrierAccept.Shape × ℚ)} (h : ∀ r∈rs,0 ≤ r.2) (σ : CarrierAccept.Shape) :
    0 ≤ rowMass rs σ := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    refine add_nonneg ?_ (ih fun v m => h v (List.mem_cons_of_mem _ m))
    split
    · exact h r List.mem_cons_self
    · exact le_rfl

theorem rowMassGe {l : List CarrierAccept.Shape} {m : CarrierAccept.Shape → ℚ} (nn : ∀ τ,0 ≤ m τ) {σ : CarrierAccept.Shape}
    (h : σ ∈ l) : m σ ≤ rowMass (l.map fun τ => (τ,m τ)) σ := by
  have all : ∀ (l : List CarrierAccept.Shape),∀ r∈l.map (fun τ => (τ,m τ)),0 ≤ r.2 := by
    intro l r hr
    obtain ⟨τ,_,rfl⟩ := List.mem_map.mp hr
    exact nn τ
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons τ l ih =>
    rw [List.map_cons,rowMass]
    by_cases e : τ=σ
    · subst e
      simp only [if_true]
      exact le_add_of_nonneg_right (rowMassNN (all l) τ)
    · rw [if_neg e,zero_add]
      rcases List.mem_cons.mp h with h|h
      · exact absurd h.symm e
      · exact ih h

/-- A live strip is the strip of an available bin with the same census. -/
theorem liveBin {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {t : Colors.Strip}
    (h : ∃ y : Anonymous,y.live g q f d M z ∧ y.P=p ∧ y.strip=t) :
    ∃ b : Bin n,b.available g q f d M z ∧ b.P=p ∧ (anon z (chart g d b)).strip=t := by
  obtain ⟨y,⟨x,⟨b,hb,rfl⟩,rfl⟩,hp,ht⟩ := h
  exact ⟨b,hb,hp,ht⟩

theorem binLoad {g q f d : ℕ} {M : Policies} {z : Lanes n} {b : Bin n}
    (h : b.available g q f d M z) : b.P.load ≤ n := by
  obtain ⟨u,_,_,rfl⟩ := h
  exact loadLe u.next

/-- **The reduction.** The physical bin bound gives `Supplies` for the table of `B`. -/
theorem suppliesOf {g q f d : ℕ} {M : Policies} {B : Census → CarrierAccept.Shape → ℚ}
    (bound : BinBound (n:=n) g q f d M B) : Supplies (n:=n) g q f d M (binTable n B) := by
  intro z p U live ne
  obtain ⟨t0,ht0⟩ := ne
  obtain ⟨b0,hb0,hp0,_⟩ := liveBin (live t0 ht0)
  refine ⟨memCensuses (hp0 ▸ binLoad hb0),fun σ => ?_⟩
  let W := U.filter fun t => shapeOf t.block=σ
  have rowsNN : ∀ r∈(binTable n B).rows p,0 ≤ r.2 := fun r hr =>
    (binTable n B).valid p (memCensuses (hp0 ▸ binLoad hb0)) r hr |>.2
  by_cases empty : W=∅
  · show (∑ t∈W,massOf t.block) ≤ _
    rw [empty,sum_empty]
    exact rowMassNN rowsNN σ
  obtain ⟨t1,ht1⟩ := nonempty_iff_ne_empty.mpr empty
  have pick (t) (ht : t∈W) :
      ∃ b : Bin n,b.available g q f d M z ∧ b.P=p ∧ (anon z (chart g d b)).strip=t :=
    liveBin (live t (mem_filter.mp ht).1)
  let φ : Colors.Strip → Bin n := fun t =>
    if h : ∃ b : Bin n,b.available g q f d M z ∧ b.P=p ∧ (anon z (chart g d b)).strip=t
    then h.choose else b0
  have spec (t) (ht : t∈W) :
      (φ t).available g q f d M z ∧ (φ t).P=p ∧ (anon z (chart g d (φ t))).strip=t := by
    have h := pick t ht
    simp only [φ,dif_pos h]
    exact h.choose_spec
  have inj : Set.InjOn φ W := by
    intro t ht t' ht' e
    rw [←(spec t ht).2.2,←(spec t' ht').2.2]
    exact congrArg (fun b => (anon z (chart g d b)).strip) e
  let V := W.image φ
  have shape (t) (ht : t∈W) : shapeOf (binBlock g d (φ t))=σ := by
    rw [←anonBlock g d z,(spec t ht).2.2]
    exact (mem_filter.mp ht).2
  have inV : ∀ b∈V,b.available g q f d M z ∧ b.P=p ∧ shapeOf (binBlock g d b)=σ := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact ⟨(spec t ht).1,(spec t ht).2.1,shape t ht⟩
  have injV : Set.InjOn (fun b => (anon z (chart g d b)).strip) V := by
    intro b hb b' hb' e
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨t',ht',rfl⟩ := mem_image.mp hb'
    have : t=t' := by
      have e' : (anon z (chart g d (φ t))).strip=(anon z (chart g d (φ t'))).strip := e
      rw [(spec t ht).2.2,(spec t' ht').2.2] at e'
      exact e'
    rw [this]
  have sumEq : (∑ t∈W,massOf t.block) = ∑ b∈V,massOf (binBlock g d b) := by
    rw [sum_image inj]
    refine sum_congr rfl fun t ht => ?_
    rw [←anonBlock g d z,(spec t ht).2.2]
  have mem : σ ∈ shapesUpTo n := by
    rw [←shape t1 ht1]
    refine memShapes (binShape g d _) ?_
    rw [←anonBlock g d z,(spec t1 ht1).2.2]
    obtain ⟨y,hy,-,e⟩ := live t1 (mem_filter.mp ht1).1
    have v := (part_eq hy).1
    rw [←e]
    exact ⟨v.1,v.2.1,v.2.2.1⟩
  show (∑ t∈W,massOf t.block) ≤ _
  rw [sumEq]
  exact (bound z p σ V inV injV).trans ((le_max_left _ _).trans
    (rowMassGe (m:=fun τ => max (B p τ) 0) (fun τ => le_max_right _ _) mem))

/-- `paidSupply` with the tables of the bin bounds. Only `BinBound` remains of `accept`. -/
theorem paidBins {p : ℕ} {J : Type} {s q f : ℕ}
    (S : J → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i l,stable (S i l))
    (initial : ∀ i t l,ready (goal (B i) t) s (S i l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies) (W : ℕ → Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s,BinBound (n:=p) g q f d M (W d)) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s (rolled fun d => (binTable p (W d)).step d) :=
  paidSupply S D H C B h h4 hs hq vr ok initial hot g M (fun d => binTable p (W d))
    (fun d m => suppliesOf (bound d m)) i

#print axioms memCensuses
#print axioms binShape
#print axioms memShapes
#print axioms suppliesOf
#print axioms paidBins
end Coins.Account.CarrierSupply
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
