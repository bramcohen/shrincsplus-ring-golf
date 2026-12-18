import Uniform2754HighSourceOrbitReturnMass
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 1700
theorem unionPay {X : Type} [DecidableEq X] (S T : Finset X) (f : X → ℕ) :
    (∑ x ∈ S ∪ T, f x) ≤ (∑ x ∈ S, f x) + ∑ x ∈ T, f x := by
  rw [←sum_union_inter]
  exact Nat.le_add_right _ _

theorem manyPay {X Y : Type} [DecidableEq X] [DecidableEq Y] (S : Finset X) (T : X → Finset Y) (f : Y → ℕ) :
    (∑ y ∈ S.biUnion T, f y) ≤ ∑ x∈S, ∑ y ∈ T x, f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [biUnion_insert,sum_insert hx]
    exact (unionPay _ _ _).trans (Nat.add_le_add_left ih _)

variable {H : Type} [Fintype H] (p : Tapes H)
def send (r : ℕ) (a : H) := step (p.pos a r) (!(p.dir a r))

theorem cost (t : ℕ) (A : Finset Site) (i : ℕ) (u : t+(i+1) ≤ 46)
    (f : Site → ℕ) (M : ℕ) (cap : ∀ z, (hits A (i+1) z).card ≤ M) :
    (∑ d∈demand A i (known p (t+i)), (f (step (seek i d) false)+f (step (seek i d) true))) ≤
    (∑ d∈demand A (i+1) (known p (t+(i+1))),f (seek (i+1) d)) +
    ∑ j, M*f (send p (t+i) j) := by
  letI : DecidableEq H := Classical.typeDecidableEq H
  let S := (demand A i (known p (t+i))) ×ˢ (univ : Finset Bool)
  let a := send p (t+i)
  let B := univ.biUnion (fun j => hits A (i+1) (a j))
  have v : S.image advance ⊆ demand A (i+1) (known p (t+(i+1))) ∪ B := by
    intro y hy
    obtain ⟨⟨x,b⟩,h,rfl⟩ := mem_image.mp hy
    obtain ⟨d,m⟩ := mem_filter.mp (mem_product.mp h).1
    have dk : advance (x,b) ∈ deck A (i+1) := by
      have z : x.2 < 2^i := mem_range.mp (mem_product.mp d).2
      refine mem_product.mpr ⟨(mem_product.mp d).1,mem_range.mpr ?_⟩
      cases b <;> simp [advance,pow_succ] <;> omega
    have joined := (mem_filter.mp m).2
    rw [show 46-(t+i)=46-(t+(i+1))+1 by omega,Joined] at joined
    rcases joined b with j|⟨k,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨dk,mem_filter.mpr ⟨mem_univ _,by
        rw [nextSeek,←Nat.add_assoc];exact j⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨dk,by rw [nextSeek];exact e.symm⟩⟩)
  let w (x : Point) := f (seek (i+1) x)
  have b : (∑ d∈B,w d) ≤ ∑ j,M*f (a j) := by
    refine (manyPay _ _ w).trans (sum_le_sum ?_)
    intro j _
    calc
      _ = ∑ _∈hits A (i+1) (a j),f (a j) := by
        apply sum_congr rfl
        intro d hd
        exact congrArg f (show seek (i+1) d = a j from (mem_filter.mp hd).2)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (cap _)
  have z := (sum_le_sum_of_subset (f:=w) v).trans ((unionPay _ _ _).trans (Nat.add_le_add_left b _))
  unfold S w at z
  rw [sum_image advanceInj.injOn,sum_product] at z
  simp_rw [Fintype.sum_bool,nextSeek,add_comm (f (step _ true))] at z
  exact z
#print axioms cost
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] (p : Tapes H)
def rebate (E : Finset Site) (r h m : ℕ) :=
    ∑ a, m*counts (mark E) h (p.pos a r)

theorem onePay (E : Finset Site) (r h m M : ℕ) (hm : m ≤ M) (a : H) :
    M*counts (mark (univ \ E)) h (send p r a) + m*counts (mark E) (h+1) (p.pos a r) ≤
    M*2^h + m*counts (mark E) h (p.pos a (r+1)) := by
  have s := counted (mark E) (p.dir a r) h (p.pos a r)
  rw [←p.follows] at s
  change _ + counts (mark E) h (send p r a) = _ at s
  rw [←s,Nat.mul_add,←countAll E h (send p r a),Nat.mul_add]
  have u := Nat.mul_le_mul_right (counts (mark E) h (send p r a)) hm
  omega

theorem sumPay (E : Finset Site) (r h m M : ℕ) (hm : m ≤ M) :
    (∑ a, M*counts (mark (univ \ E)) h (send p r a)) + rebate p E r (h+1) m ≤
    Fintype.card H*(M*2^h) + rebate p E (r+1) h m := by
  have s := sum_le_sum (s:=univ) fun a _ => onePay p E r h m M hm a
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at s
  exact s

def unpaid (t : ℕ) (A E : Finset Site) (i h : ℕ) :=
    ∑ d∈demand A i (known p (t+i)), counts (mark (univ \ E)) h (seek i d)

theorem transfer (t : ℕ) (A E : Finset Site) (i h m M : ℕ) (u : t+(i+1) ≤ 46)
    (hm : m ≤ M) (cap : ∀ z, (hits A (i+1) z).card ≤ M) :
    unpaid p t A E i (h+1) + rebate p E (t+i) (h+1) m ≤
    unpaid p t A E (i+1) h + rebate p E (t+(i+1)) h m + Fintype.card H*(M*2^h) := by
  have a := cost p t A i u (counts (mark (univ \ E)) h) M cap
  have b := sumPay p E (t+i) h m M hm
  unfold unpaid
  simp only [counts]
  rw [Nat.add_assoc t i 1] at b
  omega
#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
