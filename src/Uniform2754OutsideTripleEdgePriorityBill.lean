import Uniform2754OutsideTripleEdgePriority
import Uniform2754OutsideTripleEdgeTrafficOrders
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor Repair Interior Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
variable {n j : ℕ} {T : List ℕ} {D : Traffic n} {E : Fin n → Trace}

def requireDigits (u : Vector11) (A B : Finset ℕ) (v : Vector11) :=
  wins u A v ∧ losses u B v

def netFee (k : Fin 3) (r : Ticket) (D : Traffic n) (T : List ℕ) (i : Fin n) (E : Trace) :=
  ∑ U ∈ (D.times i).powerset, charge k (E ++ sheetTrace k r D i U)
    (requireDigits (draw k r).2.1 U (lost D T i))

def net (k : Fin 3) (r : Ticket) (D : Traffic n) (T : List ℕ) (E : Fin n → Trace) :=
  ∏ i, netFee k r D T i (E i)

def tests (k : Fin 3) (r : Ticket) (D : Traffic n) (T : List ℕ) (i : Fin n) (E : Trace)
    (x : Ticket) :=
  seen k E x ∧ sheetTest k r D i x ∧ losses (draw k r).2.1 (lost D T i) (draw k x).2.1

theorem netLocal (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket)
    (i : Fin n) {E : Trace} (p : appendable j E) (z : Tensor.Terminal) :
    localCost k (tests k r D T i E) z ≤ netFee k r D T i E * baseCost k z := by
  rw [localProb,netFee,sum_mul]
  let P := fun U => order k (E ++ sheetTrace k r D i U) (requireDigits (draw k r).2.1 U (lost D T i))
  apply bucketUnion _ _ (fun U x => tag k x=z ∧ P U x)
  · rintro x ⟨a,s,⟨U,m,v,g⟩,w⟩
    exact ⟨U,m,a,(fun t ht => (List.mem_append.mp ht).elim (s t) (v t)),g,w⟩
  intro U _
  rw [←localProb]
  obtain ⟨e,b⟩ := fitTight h hj (Event.path k r) i U
  obtain ⟨u,t⟩ := p _ e b
  exact localBound k u t _ z

theorem netBill (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket)
    (p : ∀ i, appendable j (E i)) (B : Bucket n → Prop)
    (hit : ∀ a,B a → (∀ i, seen k (E i) (a i)) ∧ serves k r (tag k ∘ a)) :
    (∑ a, priority D T k r a * Masks.ind (B a)) ≤
      net k r D T E * ∑ a : Bucket n, taken k r a := by
  let P := fun i => tests k r D T i (E i)
  have q := Tensor.dominated P (tag k) (fun z => Masks.ind (serves k r z))
    (fun _ => indNN _) (fun i => netFee k r D T i (E i)) (by
      intro i z
      have a := netLocal h hj k r i (p i) z
      unfold localCost baseCost at a
      convert a using 2 <;> congr! 3)
  unfold avg at q
  rw [←mul_div_assoc] at q
  refine le_trans ?_ ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp q)
  apply sum_le_sum
  intro a _
  by_cases s : eligible D T k r a ∧ B a
  · obtain ⟨v,g⟩ := hit a s.2
    have e : ∀ i,P i (a i) := fun i => ⟨v i,sheetSeen s.1.1 i,s.1.2 i⟩
    unfold priority Masks.ind
    rw [if_pos s.1,if_pos s.2,if_pos e,if_pos g]
  have u : priority D T k r a * Masks.ind (B a)=0 := by
    unfold priority Masks.ind
    split_ifs <;> simp_all only [mul_zero,zero_mul,mul_one,one_mul] <;> tauto
  rw [u]
  exact mul_nonneg (indNN _) (indNN _)

theorem netOrders (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket) (v : Names n) :
    (∑ a, priority D T k r a * booked k j r v a) ≤
      net k r D T (pin k j r v) * ∑ a : Bucket n, taken k r a :=
  netBill h hj k r (pinBound k r v hj)
    (fun a => (∀ i,assigned k j r v i (a i)) ∧ serves k r (tag k ∘ a))
    (fun _ e => ⟨fun i => assignedSeen (e.1 i),e.2⟩)

theorem netRest (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket) :
    (∑ a, priority D T k r a * taken k r a) ≤
      net k r D T (fun _ => []) * ∑ a : Bucket n, taken k r a := by
  have u (i : Fin n) : appendable j [] := fun _ e t => ⟨e,by simpa using t.trans (by omega : j ≤ 33)⟩
  exact netBill h hj k r (E:=fun _ => []) u (fun a => serves k r (tag k ∘ a))
    (fun _ e => ⟨by simp [seen],e⟩)

#print axioms netOrders
#print axioms netRest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
