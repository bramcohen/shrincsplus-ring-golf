import Uniform2754ChainLateProofRowShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def anySchedule (k : Fin 3) (b : Fin 11) (x : Ticket) (y : Bucket n) (j : ℕ)
    (r : Fin n → ℕ) (M : Finset Mask) :=
  ∃ a : Schedule n j, respects k x y r a ∧ doubles a b ∈ M

theorem menuRank (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (px : ∀ z, Event.path k (X z) = Event.path k x)
    (py : ∀ z l, Event.path k (Y z l) = Event.path k (y l))
    (dx : ∀ z, ∀ i : Fin 4, Event.digits (X z) (4*b.val+i.val) = vec b.val z.2 i)
    (dy : ∀ z l, ∀ i : Fin 4, Event.digits (Y z l) (4*b.val+i.val) = vec b.val (z.1 l) i) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧ ∀ M : Finset Mask,
      avg (fun z => Masks.ind (anySchedule k b (X z) (Y z) j r M)) ≤
        ∑ m ∈ M, Single.digitCost b (j-4*b.val) m q := by
  obtain ⟨q,v,e⟩ := fixedRuns k x y r b j hb off
  refine ⟨q,v,fun M => ?_⟩
  let f := fun (z : Row (Fin n) b) (m : Mask) => Masks.ind (ShortMask b (j-4*b.val) m q z)
  have nn (z m) : 0 ≤ f z m := by unfold f Masks.ind; split <;> norm_num
  refine le_trans (b:=avg (fun z => ∑ m ∈ M, f z m)) (avgMono ?_) ?_
  · intro z
    by_cases h : anySchedule k b (X z) (Y z) j r M
    · rw [Masks.ind,if_pos h]
      obtain ⟨a,m,mem⟩ := h
      have test : ShortMask b (j-4*b.val) (doubles a b) q z := by
        intro i hi
        refine Iff.trans (rowHit k b q z (X z) (Y z) r i (dx z i) (fun l => dy z l i) ?_).symm
          (maskHit m b hb i hi)
        intro l
        rw [← e i hi l]
        simp only [cutEvent,px,py]
      have one : f z (doubles a b) = 1 := if_pos test
      exact one.ge.trans (single_le_sum (fun m _ => nn z m) mem)
    · rw [Masks.ind,if_neg h]
      exact sum_nonneg (fun m _ => nn z m)
  · simp_rw [← Single.averageTest]
    unfold avg
    rw [sum_comm,sum_div]
#print axioms menuRank
def rankEquiv (n : ℕ) : Ranks (Fin n) ≃ (∀ i : Fin 11, Row (Fin n) i) where
  toFun r i := (r.1 i,r.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowProduct (f : ∀ b : Fin 11, Row (Fin n) b → ℚ) :
    avg (fun z : Ranks (Fin n) => ∏ b, f b (z.1 b,z.2 b)) = ∏ b, avg (f b) := by
  rw [avgCongr (rankEquiv n)]
  change avg (fun z : ∀ b : Fin 11, Row (Fin n) b => ∏ b, f b (z b)) = _
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

def rowCost (b : Fin 11) (j : ℕ) (q : Fin n → Choice) (M : Finset Mask)
    (z : Row (Fin n) b) :=
  ∑ m ∈ M, Masks.ind (ShortMask b (j-4*b.val) m q z)

theorem rowCostAvg (b : Fin 11) (j : ℕ) (q : Fin n → Choice) (M : Finset Mask) :
    avg (rowCost b j q M) = ∑ m ∈ M, Single.digitCost b (j-4*b.val) m q := by
  simp_rw [← Single.averageTest]
  unfold avg rowCost
  rw [sum_comm,sum_div]

theorem allRows (j : ℕ) (q : Fin 11 → Fin n → Choice) (M : Fin 11 → Finset Mask)
    (P : Ranks (Fin n) → Prop)
    (witness : ∀ z, P z → ∀ b : Fin 11, 4*b.val ≤ j →
      ∃ m ∈ M b, ShortMask b (j-4*b.val) m (q b) (z.1 b,z.2 b)) :
    avg (fun z => Masks.ind (P z)) ≤
      ∏ b : Fin 11, if 4*b.val ≤ j then
        ∑ m ∈ M b, Single.digitCost b (j-4*b.val) m (q b) else 1 := by
  let f := fun (b : Fin 11) (z : Row (Fin n) b) =>
    if 4*b.val ≤ j then rowCost b j (q b) (M b) z else (1:ℚ)
  have nn (b z) : 0 ≤ f b z := by
    unfold f
    split
    · exact sum_nonneg fun m _ => by unfold Masks.ind;split <;> norm_num
    · exact zero_le_one
  refine le_trans (b:=avg (fun z : Ranks (Fin n) => ∏ b, f b (z.1 b,z.2 b))) (avgMono ?_) ?_
  · intro z
    by_cases h : P z
    · rw [Masks.ind,if_pos h]
      refine le_trans (b:=∏ _b : Fin 11, (1:ℚ)) (by simp)
        (prod_le_prod (fun _ _ => zero_le_one) ?_)
      intro b _
      unfold f
      split
      · rename_i le
        obtain ⟨m,hm,good⟩ := witness z h b le
        unfold rowCost
        refine le_trans ?_ (single_le_sum (fun m _ => ?_) hm)
        · rw [Masks.ind,if_pos good]
        · unfold Masks.ind;split <;> norm_num
      · exact le_rfl
    · rw [Masks.ind,if_neg h]
      exact prod_nonneg fun b _ => nn b _
  · rw [rowProduct]
    apply le_of_eq
    apply prod_congr rfl
    intro b _
    by_cases h : 4*b.val ≤ j
    · simp only [f,h,if_true]
      exact rowCostAvg b j (q b) (M b)
    · let : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
      simp only [f,h,if_false]
      rw [avgConst]

#print axioms allRows
def rerank (k : Fin 3) (x : Ticket) (z : Vector11) :=
  (draw k).symm ((draw k x).1,z,(draw k x).2.2)

theorem rerankCore (k : Fin 3) (x : Ticket) (z : Vector11) :
    (draw k (rerank k x z)).1 = (draw k x).1 := by
  rw [rerank,Equiv.apply_symm_apply]

theorem rerankDigit (k : Fin 3) (x : Ticket) (z : Vector11) (b : Fin 11) (i : Fin 4) :
    Event.digits (rerank k x z) (4*b.val+i.val) = vec b.val (z b) i := by
  change Paths.ordinary (draw k (rerank k x z)).2.1 (4*b.val+i.val) = _
  rw [rerank,Equiv.apply_symm_apply,ordinaryAt _ _ b (by omega)]
  rfl

theorem rerankEvent (k : Fin 3) (x y : Ticket) (z u : Vector11)
    (r t : ℕ) (ht : t < 44) :
    cutEvent k (rerank k x z) (rerank k y u) r t = cutEvent k x y r t := by
  have e (a : Ticket) (v : Vector11) :
      (Event.path k (rerank k a v)).site t = (Event.path k a).site t := by
    rw [←drawSite k _ _ ht.le,rerankCore,drawSite k _ _ ht.le]
  have d (a : Ticket) (v : Vector11) :
      (Event.path k (rerank k a v)).dir t = (Event.path k a).dir t := by
    change Event.turn (rerank k a v) t = Event.turn a t
    rw [←sameDir k _ _ ht,rerankCore,sameDir k _ _ ht]
  simp only [cutEvent,Reentry.event,e,d]

#print axioms rerankDigit
#print axioms rerankEvent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
