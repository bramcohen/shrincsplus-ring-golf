import Uniform2754OutsideTripleEdgeTailPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 18000
variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

def loose (k : Fin 3) (x : Ticket) (i h d : ℕ) (H : Fin n → Ticket → Prop)
    (g : List Tile) (b : Bucket n) :=
  history H b ∧ ∃ ys, realization k x i h b ys ∧ ys.map forget=g ∧ ys.length=d ∧
    shape k (Event.path k x) i ys b

theorem loosePrice (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    (g : List Tile) (d : ℕ) (hd : d≤11) :
    probability (loose k x i h d H g) ≤ probability (history H) *
      Uniform2754.HighSource.sizeFactor d * orderedCost univ v.fee d := by
  let B := fun S (σ : Equiv.Perm (Fin d)) (b : Bucket n) => history H b ∧
    ∃ ys, realization k x i h b ys ∧ ys.map forget=g ∧ ys.length=d ∧ owners ys=S ∧
      Uniform2754.HighSource.keys S σ=ys.map Mark.key ∧ shape k (Event.path k x) i ys b
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,ys,m,q,e,u⟩
    have c := menuCode m hh (Or.inr (e.trans_le hd))
    rw [e] at c
    obtain ⟨σ,r⟩ := c.2.2
    exact ⟨_,c.2.1,σ,a,ys,m,q,e,rfl,r,u⟩
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,hb,ys,e,q,len,r,w,_⟩ := t
    obtain ⟨D,_⟩ := v.describe hh last e hb
    have u := descriptionCost D
    rw [r,len] at u
    refine le_trans ?_ u
    apply probMono
    rintro b ⟨a,zs,_,q',_,_,w',z⟩
    have eq := uniqueMarks (q.trans q'.symm) (w.symm.trans w')
    rw [eq]
    exact ⟨a,z⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  have nn : 0 ≤ Uniform2754.HighSource.sizeFactor d := by unfold Uniform2754.HighSource.sizeFactor;split <;> norm_num
  exact mul_nonneg (mul_nonneg (probNN _) nn) (prod_nonneg (fun a _ => v.nn a))

def early (k : Fin 3) (x : Ticket) (i h : ℕ) (H : Fin n → Ticket → Prop) (b : Bucket n) :=
  ∃ d∈Icc 7 11, ∃ g∈templates h d, loose k x i h d H g b

theorem earlyPrice (v : Incoming k n i x H) (ht : h=10 ∨ h=11) (last : i+h ≤ 44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (early k x i h H) ≤
      probability (history H) * orderedCost univ v.fee 7 * shapesThrough n limits := by
  have hh : h≤11 := by omega
  rw [shapesThrough,mul_sum]
  apply bucketUnion _ _ (fun d b => ∃ g∈templates h d,loose k x i h d H g b) _ (fun _ t => t)
  intro d hd
  obtain ⟨a,q⟩ := mem_Icc.mp hd
  have w := bucketUnion (fun b => ∃ g∈templates h d,loose k x i h d H g b) (templates h d)
    (loose k x i h d H)
    (fun _ => probability (history H) * Uniform2754.HighSource.sizeFactor d * orderedCost univ v.fee d)
    (fun _ u => u) (fun g _ => loosePrice v hh last g d q)
  rw [sum_const,nsmul_eq_mul] at w
  have pos : 0 ≤ Uniform2754.HighSource.sizeFactor d := by unfold Uniform2754.HighSource.sizeFactor;split <;> norm_num
  have p := mul_nonneg (probNN (history H)) pos
  have z : 0 ≤ orderedCost univ v.fee d := by
    rw [orderedCost,subsetCost]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg (fun a _ => v.nn a))
  have u := seventh univ v.fee (d-7) v.nn excess
  rw [card_univ,Fintype.card_fin,Nat.add_sub_of_le a] at u
  refine w.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (limitCard ht d hd)) (mul_nonneg p z)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u p) (by positivity)).trans ?_
  unfold tailRatio
  exact le_of_eq (by ring)

#print axioms earlyPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
