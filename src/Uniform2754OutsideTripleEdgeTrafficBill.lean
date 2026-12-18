import Uniform2754OutsideTripleEdgeTrafficReach
import Uniform2754OutsideTripleEdgeTracePins
import Uniform2754OutsideTripleInteriorGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor Repair Interior
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {n j : ℕ} {T : List ℕ} {D : Traffic n} {k : Fin 3} {r : Ticket} {E : Fin n → Trace}

def individual (k : Fin 3) (r : Ticket) (D : Traffic n) (i : Fin n) (E : Trace) :=
  ∑ U ∈ (D.times i).powerset, charge k (E ++ sheetTrace k r D i U) (wins (draw k r).2.1 U)

def amount (k : Fin 3) (r : Ticket) (D : Traffic n) (E : Fin n → Trace) :=
  ∏ i, individual k r D i (E i)

theorem localProb (k : Fin 3) (P : Ticket → Prop) (z : Tensor.Terminal) :
    localCost k P z = probability (fun x => tag k x = z ∧ P x) := by
  apply congrArg avg
  funext x
  by_cases q : tag k x = z <;> simp [q,Masks.ind]

theorem oneBill (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket)
    (i : Fin n) {E : Trace} (p : appendable j E) (z : Tensor.Terminal) :
    localCost k (fun x => seen k E x ∧ sheetTest k r D i x) z ≤
      individual k r D i E * baseCost k z := by
  rw [localProb,individual,sum_mul]
  let P := fun U => order k (E ++ sheetTrace k r D i U) (wins (draw k r).2.1 U)
  apply bucketUnion _ _ (fun U x => tag k x=z ∧ P U x)
  · rintro x ⟨a,s,U,m,v,g⟩
    exact ⟨U,m,a,(fun t ht => (List.mem_append.mp ht).elim (s t) (v t)),g⟩
  intro U _
  rw [←localProb]
  obtain ⟨e,b⟩ := fitTight h hj (Event.path k r) i U
  obtain ⟨u,t⟩ := p _ e b
  exact localBound k u t _ z

theorem trafficBill (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket)
    (p : ∀ i, appendable j (E i)) :
    (∑ a, D.weight k r a * Masks.ind ((∀ i, seen k (E i) (a i)) ∧ serves k r (tag k ∘ a))) ≤
      amount k r D E * ∑ a : Bucket n, taken k r a := by
  let P := fun i x => seen k (E i) x ∧ sheetTest k r D i x
  have q := Tensor.dominated P (tag k) (fun z => Masks.ind (serves k r z))
    (fun _ => ite_nonneg zero_le_one le_rfl)
    (fun i => individual k r D i (E i)) (by
      intro i z
      have a := oneBill h hj k r i (p i) z
      unfold localCost baseCost at a
      convert a using 2 <;> congr! 3)
  unfold avg at q
  rw [←mul_div_assoc] at q
  refine le_trans ?_ ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp q)
  apply sum_le_sum
  intro a _
  by_cases s : D.along k r a ∧ ∀ i,seen k (E i) (a i)
  · have e : ∀ i,P i (a i) := fun i => ⟨s.2 i,sheetSeen s.1 i⟩
    simp only [Traffic.weight,s.2,implies_true,true_and,Masks.ind,if_pos s.1,if_pos e,one_mul,le_refl]
  have u : D.weight k r a * Masks.ind ((∀ i, seen k (E i) (a i)) ∧ serves k r (tag k ∘ a))=0 := by
    unfold Traffic.weight Masks.ind
    split_ifs <;> simp_all only [mul_zero,zero_mul,mul_one,one_mul] <;> tauto
  rw [u]
  exact mul_nonneg (Window.indNN _) (Window.indNN _)

#print axioms trafficBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
