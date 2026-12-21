import Uniform2754ChainLateProofTraceStarts
import Uniform2754ChainLateProofTracePending

/-! Charge a feasible trace only once, at its largest realized net cost.
Retain the joint rank constraints, and test each helper against the
common target before averaging over that target. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
namespace StopCover.Projection
variable {n j : ℕ} (k : Fin 3) (p : Profile)

def plain (_ : Input n j) := ()

def active (n j : ℕ) : Finset (Trace n j) :=
  (keys k p (plain (n:=n) (j:=j))).image Prod.fst

def cap (z : Trace n j) : ℚ :=
  let S := (keys k p (plain (n:=n) (j:=j))).filter fun t => t.1 = z
  (insert 0 (S.image fun t => t.2.1)).max' (insert_nonempty _ _)

theorem cap_le_iff (z : Trace n j) (c : ℚ) :
    cap k p z ≤ c ↔ 0 ≤ c ∧ ∀ x b s, realizes k x b p z s →
      netCharge k x b j (finish z) s ≤ c := by
  unfold cap
  simp only [max'_le_iff,mem_insert,mem_image,mem_filter,keys_iff]
  constructor
  · intro h
    refine ⟨h 0 (.inl rfl),?_⟩
    intro x b s ok
    let w : Input n j := (x,b,z,s)
    exact h _ (.inr ⟨key k plain w,⟨⟨w,ok,rfl⟩,rfl⟩,rfl⟩)
  · rintro ⟨nn,h⟩ q (rfl | ⟨t,⟨⟨⟨x,b,z',s⟩,ok,rfl⟩,e⟩,rfl⟩)
    · exact nn
    · change z' = z at e
      subst z'
      exact h x b s ok

def possible (z : Trace n j) (x : Ticket) (i : Fin n) (y : Ticket) :=
  ∃ t : Key n j Unit, t.1 = z ∧ laneEvent k p plain t x i y

def gates (z : Trace n j) (u : Ranks (Fin n)) := tests z u ∧ pendingTests z u

def bill (z : Trace n j) :=
  avg (fun x => ∏ i, probability (fun y => visits k z x i y ∧ starts k z x i y)) *
    (cap k p z * probability (gates z))

theorem envelope (hn : 0 < n) (hj : j < 44) (hp : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * ∑ z ∈ active k p n j, bill k p z := by
  let test := fun (z : Trace n j) u => cap k p z * Masks.ind (gates z u)
  let lane := fun (z : Trace n j) x i y => Masks.ind (possible k p z x i y)
  have bounds (z : Trace n j) := (cap_le_iff k p z _).mp (le_refl (cap k p z))
  refine le_trans (groupedBudget k hn hj hp (active k p n j) id test lane ?_ ?_ ?_ ?_) ?_
  · intro z _ u
    unfold test
    apply mul_nonneg (bounds z).1
    unfold Masks.ind
    split <;> simp
  · intro z _ x i y
    unfold lane Masks.ind
    split <;> simp
  · intro z _ x i y u v
    simp only [lane,possible,laneEvent,rerankCore]
  · intro x b z s h
    let w : Input n j := (x,b,z,s)
    have mem : key k plain w ∈ keys k p plain := (keys_iff k p plain _).mpr ⟨w,h,rfl⟩
    have hr : gates z (oldRanks k x b) := ⟨realizedTests h,realizedPending h⟩
    have hl (i : Fin n) : lane z x i (b i) = 1 :=
      if_pos (show possible k p z x i (b i) from ⟨key k plain w,rfl,w,h,rfl,rfl,rfl⟩)
    refine ⟨z,mem_image.mpr ⟨_,mem,rfl⟩,rfl,s,h.1.1,h.1.2.1,?_⟩
    simp only [groupedPrice,hl,prod_const_one,one_mul,test,Masks.ind,if_pos hr,mul_one]
    exact (bounds z).2 x b s h
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply sum_le_sum
    intro z _
    unfold bill test
    rw [avgTimes]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (bounds z).1 (probNN _))
    apply avgMono
    intro x
    refine prod_le_prod (fun i _ => probNN (possible k p z x i)) ?_
    intro i _
    apply probMono
    rintro y ⟨t,rfl,h⟩
    exact ⟨laneVisits hj h,laneStarts hj h⟩

#print axioms envelope
end StopCover.Projection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
