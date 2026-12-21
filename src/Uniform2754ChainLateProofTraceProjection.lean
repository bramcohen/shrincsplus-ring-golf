import Uniform2754ChainLateProofTraceProduct

/-! A finite product bound from any labeling of realized histories.
Keep one common rank event for a class. For the path probabilities,
project that class separately to each helper with target core fixed.
The label may retain further information such as which lane served. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
namespace StopCover
namespace Projection
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

abbrev Input (n j : ℕ) := Ticket × Bucket n × Trace n j × Finset (Fin n)
abbrev Key (n j : ℕ) (I : Type) := Trace n j × ℚ × I

variable {n j : ℕ} {I : Type} (k : Fin 3) (p : Profile) (tag : Input n j → I)

def valid (w : Input n j) := realizes k w.1 w.2.1 p w.2.2.1 w.2.2.2

def key (w : Input n j) : Key n j I :=
  (w.2.2.1, netCharge k w.1 w.2.1 j (finish w.2.2.1) w.2.2.2, tag w)

private def entries {A B : Type} [Fintype A] (P : A → Prop) (f : A → B) :=
  @Finset.image A B (Classical.typeDecidableEq B) f (univ.filter P)

private theorem entries_iff {A B : Type} [Fintype A] (P : A → Prop) (f : A → B) (t : B) :
    t ∈ entries P f ↔ ∃ a, P a ∧ f a = t := by
  simp only [entries,mem_image,mem_filter,mem_univ,true_and]

@[irreducible] def keys : Finset (Key n j I) := entries (valid k p) (key k tag)

theorem keys_iff (t : Key n j I) :
    t ∈ keys k p tag ↔ ∃ w, valid k p w ∧ key k tag w = t :=
  by unfold keys; exact entries_iff (valid k p) (key k tag) t

def rankEvent (t : Key n j I) (u : Ranks (Fin n)) :=
  ∃ w, valid k p w ∧ key k tag w = t ∧ oldRanks k w.1 w.2.1 = u

def laneEvent (t : Key n j I) (x : Ticket) (i : Fin n) (y : Ticket) :=
  ∃ w, valid k p w ∧ key k tag w = t ∧
    (draw k w.1).1 = (draw k x).1 ∧ (draw k (w.2.1 i)).1 = (draw k y).1

theorem chargeNN (t : Key n j I) (ht : t ∈ keys k p tag) : 0 ≤ t.2.1 := by
  obtain ⟨w,_,rfl⟩ := (keys_iff k p tag t).mp ht
  have pos (i : Fin n) : 0 ≤ rawFactor k w.1 (w.2.1 i) j (finish w.2.2.1 i) := by
    unfold rawFactor
    split_ifs <;> norm_num
  exact div_nonneg (prod_nonneg fun i _ => pos i) (prod_nonneg fun i _ => pos i)

def amount (t : Key n j I) :=
  avg (fun x => ∏ i, probability (laneEvent k p tag t x i)) *
    (t.2.1 * probability (rankEvent k p tag t))

theorem projected (hn : 0 < n) (hj : j < 44) (hp : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * ∑ t ∈ keys k p tag, amount k p tag t := by
  let test := fun (t : Key n j I) u => t.2.1 * Masks.ind (rankEvent k p tag t u)
  let lane := fun (t : Key n j I) x i y => Masks.ind (laneEvent k p tag t x i y)
  have eq (t : Key n j I) : amount k p tag t =
      avg (fun x => ∏ i, avg (lane t x i)) * avg (test t) := by
    unfold amount test probability
    rw [avgTimes]
  simp_rw [eq]
  refine groupedBudget k hn hj hp (keys k p tag) Prod.fst test lane ?_ ?_ ?_ ?_
  · intro t ht u
    unfold test
    apply mul_nonneg (chargeNN k p tag t ht)
    unfold Masks.ind
    split <;> simp
  · intro t _ x i y
    unfold lane Masks.ind
    split <;> simp
  · intro t _ x i y u v
    simp only [lane,laneEvent,rerankCore]
  · intro x b z s h
    let w : Input n j := (x,b,z,s)
    let t := key k tag w
    have hv : valid k p w := h
    have hr : rankEvent k p tag t (oldRanks k x b) := ⟨w,hv,rfl,rfl⟩
    have hl (i : Fin n) : lane t x i (b i) = 1 :=
      if_pos (show laneEvent k p tag t x i (b i) from ⟨w,hv,rfl,rfl,rfl⟩)
    have ht : t ∈ keys k p tag := by
      exact (keys_iff k p tag t).mpr ⟨w,hv,rfl⟩
    refine ⟨t,ht,rfl,
      s,h.1.1,h.1.2.1,?_⟩
    simp only [groupedPrice,hl,prod_const_one,one_mul,test,Masks.ind,if_pos hr,mul_one]
    exact le_rfl

#print axioms projected
end Projection
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
