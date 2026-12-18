import Uniform2754OutsideTripleEdgeInsidePay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

theorem orPrice {Ω : Type} [Fintype Ω] {A B C : Ω → Prop} {b c : ℚ}
    (cover : ∀ u, A u → B u ∨ C u) (p : probability B ≤ b) (q : probability C ≤ c) :
    probability A ≤ b+c := by
  have w := bucketUnion A (univ : Finset Bool) (fun i => if i then B else C)
    (fun i => if i then b else c)
    (by intro u hu; rcases cover u hu with t|t
        · exact ⟨true,mem_univ _,t⟩
        · exact ⟨false,mem_univ _,t⟩)
    (by intro i _;cases i;exact q;exact p)
  simpa [Fintype.sum_bool,add_comm] using w

def preEvent (k : Fin 3) (x : Ticket) (i h d : ℕ) (H : Fin n → Ticket → Prop)
    (S : Finset (List Tile)) (b : Bucket n) :=
  ∃ g∈S, hitRoute k x i h d H (inner d g) b

theorem prePrice (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24)
    {S : Finset (List Tile)} {Q : ℕ} (card : S.card ≤ Q) (d : ℕ) :
    probability (preEvent k x i h (7+d) H S) ≤ probability (history H) * orderedCost univ v.fee 7 *
      (2*Q*tailRatio n^d) := by
  have w := bucketUnion (preEvent k x i h (7+d) H S) S
    (fun g => hitRoute k x i h (7+d) H (inner (7+d) g))
    (fun _ => probability (history H) * 2 * orderedCost univ v.fee (7+d))
    (fun _ u => u) (fun _ _ => hitPrice v hh last _ _)
  rw [sum_const,nsmul_eq_mul] at w
  have p : 0 ≤ probability (history H) * 2 := mul_nonneg (probNN _) (by norm_num)
  have z : 0 ≤ orderedCost univ v.fee (7+d) := by
    rw [orderedCost,subsetCost]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg (fun a _ => v.nn a))
  have u := seventh univ v.fee d v.nn excess
  rw [card_univ,Fintype.card_fin] at u
  refine w.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (mul_nonneg p z)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u p) (by positivity)).trans ?_
  unfold tailRatio
  exact le_of_eq (by ring)

def tailPart (k : Fin 3) (x : Ticket) (i h : ℕ) (H : Fin n → Ticket → Prop) (b : Bucket n) :=
  history H b ∧ ∃ xs, realization k x i h b xs ∧ shape k (Event.path k x) i xs b ∧ 12≤xs.length

def tailBill (n : ℕ) := (2*(176436:ℚ)*tailRatio n^3)+(2*(12301240:ℚ)*tailRatio n^4)

theorem tailPrice (v : Incoming k n i x H) (ht : h=10 ∨ h=11) (last : i+h≤44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (tailPart k x i h H) ≤ probability (history H) * orderedCost univ v.fee 7 *
      tailBill n := by
  have hh : h≤11 := by omega
  obtain ⟨u,r⟩ := twelve ht
  rw [tailBill,mul_add]
  have l := prePrice v hh last excess u 3
  have t := prePrice v hh last excess r 4
  simp only [Nat.cast_ofNat] at l t
  refine orPrice ?_ l t
  rintro b ⟨a,xs,m,sh,g⟩
  have path := enumerated m hh
  rcases g.eq_or_lt with q|q
  · rw [←q] at path
    exact Or.inl ⟨_,List.mem_toFinset.mpr path,intoRoute m sh a hh (by omega) (by omega)⟩
  have z := takeRoutes path (min_le_left ..) g
  refine Or.inr ⟨_,List.mem_toFinset.mpr z,?_⟩
  have eq (v : List Tile) : inner 11 (v.take 12) = inner 11 v := by
    cases v <;> simp [inner,List.take_take]
  change hitRoute k x i h 11 H (inner 11 _) b
  rw [eq]
  exact intoRoute m sh a hh (by omega) (by omega)

#print axioms tailPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
