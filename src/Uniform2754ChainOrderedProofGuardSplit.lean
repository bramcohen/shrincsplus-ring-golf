import Uniform2754ChainOrderedProofTeams
import Uniform2754ChainOrderedProofLastFour
import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}


open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Close

variable (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n))

def admitSet (v : Population k n j x) (xs : List (Cover.Mark (Fin n))) := ((owners xs ∪ v.C)ᶜ).filter (lateReady v)

def block (V L : Finset (Fin n)) (a b : ℕ) :=
  (∏ i ∈ V,unscaled v xs L i) *
    guardFold V (color v xs z L) (charge (p:=p) v xs z L) a b

def pooled (V : Finset (Fin n)) (a b : ℕ) :=
  ∑ L∈(V∩admitSet v xs).powerset,block (p:=p) v xs z V L a b

theorem initial : scaledInvoice (p:=p) v xs z=pooled (p:=p) v xs z univ 0 0 := by
  have eq : sectors v xs=(admitSet v xs).powerset := by
    ext L
    simp only [sectors,mem_filter,mem_powerset,admitSet]
    exact ⟨fun h i hi => mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩,
      fun h => ⟨fun i hi => (mem_filter.mp (h hi)).1,fun i hi => (mem_filter.mp (h hi)).2⟩⟩
  unfold scaledInvoice pooled block
  rw [univ_inter,eq]
  simp_rw [asFold]

theorem ignored (V L : Finset (Fin n)) (a b : ℕ) {i : Fin n} (hi : i∉V) :
    block (p:=p) v xs z V (insert i L) a b=block (p:=p) v xs z V L a b := by
  have eq (j : Fin n) (hj : j∈V) : j≠i := fun e => hi (e ▸ hj)
  unfold block guardFold
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp [unscaled,eq _ hj]
  refine sum_congr rfl fun T hT => ?_
  have ne : ∀ j∈T,j≠i := fun j hj => eq j (mem_powerset.mp hT hj)
  have same : ∀ j∈T,color v xs z (insert i L) j=color v xs z L j := by
    intro j hj; simp [color,ne _ hj]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp [charge,ne _ hj]
  have e := filter_congr (s:=T) (fun j hj => show (color v xs z (insert i L) j=true ↔
    color v xs z L j=true) by rw [same j hj])
  have f := filter_congr (s:=T) (fun j hj => show (¬color v xs z (insert i L) j=true ↔
    ¬color v xs z L j=true) by rw [same j hj])
  rw [e,f]

theorem blockStep (V L : Finset (Fin n)) (a b : ℕ) {i : Fin n} (hi : i∉V) :
    block (p:=p) v xs z (insert i V) L a b =
    unscaled v xs L i * (block (p:=p) v xs z V L a b +
      charge (p:=p) v xs z L i * (if color v xs z L i then block (p:=p) v xs z V L (a+1) b
      else block (p:=p) v xs z V L a (b+1))) := by
  unfold block
  rw [prod_insert hi,guardFoldStep _ _ _ _ _ hi]
  split <;> ring

def rise (v : Population k n j x) (xs : List (Cover.Mark (Fin n))) (i : Fin n) := if i∈admitSet v xs then pointRate (begins v i) else 0

theorem partStep (V : Finset (Fin n)) (a b : ℕ) {i : Fin n} (hi : i∉V) :
    pooled (p:=p) v xs z (insert i V) a b =
      pooled (p:=p) v xs z V a b + charge (p:=p) v xs z ∅ i *
      (if color v xs z ∅ i then pooled (p:=p) v xs z V (a+1) b else pooled (p:=p) v xs z V a (b+1)) +
      rise v xs i * (pooled (p:=p) v xs z V a b + pooled (p:=p) v xs z V (a+1) b) := by
  have ix : i∉V∩admitSet v xs := fun h => hi (mem_inter.mp h).1
  have small (L : Finset (Fin n)) (h : L∈(V∩admitSet v xs).powerset) : i∉L :=
    fun m => ix (mem_powerset.mp h m)
  have base : (∑ L∈(V∩admitSet v xs).powerset,block (p:=p) v xs z (insert i V) L a b) =
      pooled (p:=p) v xs z V a b + charge (p:=p) v xs z ∅ i *
      (if color v xs z ∅ i then pooled (p:=p) v xs z V (a+1) b else pooled (p:=p) v xs z V a (b+1)) := by
    unfold pooled
    have eq (L : Finset (Fin n)) (h : L∈(V∩admitSet v xs).powerset) :
        color v xs z L i = color v xs z ∅ i := by simp [color,small L h]
    split <;> rename_i c <;> rw [mul_sum,←sum_add_distrib] <;> refine sum_congr rfl fun L h => ?_ <;>
      rw [blockStep _ _ _ _ _ _ _ hi,eq L h] <;>
      simp [unscaled,charge,small L h,c]


  rw [←base]
  unfold pooled
  by_cases m : i∈admitSet v xs
  · have eq : insert i V ∩ admitSet v xs=insert i (V∩admitSet v xs) := by
      ext y
      by_cases h : y=i <;> simp [h,m]
    obtain ⟨hn,hr⟩ := mem_filter.mp m
    have no := mem_compl.mp hn
    have nc : i∉v.C := fun t => no (mem_union_right _ t)
    have ns : i∉owners xs := fun t => no (mem_union_left _ t)
    rw [eq,Fourth.splitSet _ _ ix]
    congr 1
    rw [←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun L h => ?_
    rw [blockStep _ _ _ _ _ _ _ hi]
    simp only [unscaled,charge,color,ns,nc,if_false,mem_insert_self,if_true,decide_true,
      ignored _ _ _ V L _ _ hi,rise,if_pos m,one_mul]
  have eq : insert i V ∩ admitSet v xs=V∩admitSet v xs := by
    ext y
    by_cases h : y=i <;> simp [h,m]
  simp [eq,rise,m]
#print axioms partStep

def liftRate (v : Population k n j x) (i : Fin n) :=
  if i∉v.C ∧ lateReady v i then pointRate (begins v i) else 0

def rates44 (v : Population k n j x) (i : Fin n) : Rates :=
  let r := liftRate v i
  ⟨v.unit i,if i∈v.C then pointRate (j+1) else r,
    1+r,if i∈v.C then 0 else (guardUnits (begins v i)/2048)/(1+r)⟩

theorem liftNN (v : Population k n j x) (i : Fin n) : 0≤liftRate v i := by
  unfold liftRate pointRate
  split <;> positivity

theorem ordinary (V : Finset (Fin n)) (free : V ⊆ (owners xs)ᶜ) (a b : ℕ) :
    pooled (p:=p) v xs z V a b = tally V (rates44 v) countPay a b := by
  induction V using Finset.induction_on generalizing a b with
  | empty => simp [pooled,block,guardFold,tally,choices]
  | @insert i V hi ih =>
    have s : V⊆(owners xs)ᶜ := (subset_insert _ _).trans free
    have no := mem_compl.mp (free (mem_insert_self ..))
    have eq : rise v xs i=liftRate v i := by simp [rise,admitSet,liftRate,no]
    have l : 0<1+liftRate v i := add_pos_of_pos_of_nonneg (by norm_num) (liftNN v i)
    rw [partStep _ _ _ _ _ _ hi,ih s,ih s,ih s,tallyInsert _ _ _ _ _ hi,eq]
    by_cases inC : i∈v.C
    · have m : liftRate v i=0 := by simp [liftRate,inC]
      simp [rates44,color,charge,no,inC,m]
    simp [rates44,color,charge,no,inC]
    field_simp
    <;> ring
#print axioms ordinary

theorem reduce (mz : z∈xs) :
    scaledInvoice (p:=p) v xs z =
      tally (owners xs)ᶜ (rates44 v) (Fourth.carried countPay 1 (endRate p z.i)) 0 0 := by
  let V := insert z.key (owners xs)ᶜ
  have clear (S : Finset (Fin n)) (h : S ⊆ Vᶜ) :
      pooled (p:=p) v xs z (S∪V) 0 0 = pooled (p:=p) v xs z V 0 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have out : i∉V := mem_compl.mp (h (mem_insert_self ..))
      have no : i≠z.key := fun e => out (mem_insert.mpr (Or.inl e))
      have m : i∈owners xs := by
        by_contra n
        exact out (mem_insert_of_mem (mem_compl.mpr n))
      have good : i∉S∪V := fun h => (mem_union.mp h).elim hi out
      rw [insert_union,partStep _ _ _ _ _ _ good]
      simp [charge,m,no,rise,admitSet,ih ((subset_insert ..).trans h)]
  have eq := clear Vᶜ (Subset.refl _)
  rw [show Vᶜ∪V=univ by ext i;by_cases h : i∈V <;> simp [h]] at eq
  have m := owns mz
  have out : z.key∉(owners xs)ᶜ := fun q => mem_compl.mp q m
  rw [initial,eq,Fourth.linear]
  unfold V
  rw [partStep _ _ _ _ _ _ out]
  simp [rise,admitSet,color,charge,m,ordinary (p:=p) v xs z _ (Subset.refl _)]
#print axioms reduce

end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
