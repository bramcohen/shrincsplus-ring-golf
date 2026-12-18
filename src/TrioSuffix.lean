import TrioSites
import TrioProjectionRates
import TrioRates
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem region (tail : ℕ) (l : List Mark) : tail ∣ size tail l := by
  induction l with
  | nil => exact dvd_refl _
  | cons t l ih => rw [size]; exact dvd_mul_of_dvd_right ih _

theorem equalPart {x y t n : ℕ} (h : x/t = y/t) (ht : t ∣ n) : x/n = y/n := by
  obtain ⟨a,rfl⟩ := ht
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,h]

theorem keep (p : Pattern) (x y : Wire) (h : x.val/p.rest = y.val/p.rest) :
    x ∈ allowed p → y ∈ allowed p := by
  have org := equalPart h (show p.rest ∣ 2^44 by rw [←p.width]; exact region _ _)
  have same (l : List Mark) : marked p.rest x.val l ↔ marked p.rest y.val l := by
    induction l with
    | nil => exact Iff.rfl
    | cons t l ih => rw [marked,marked,equalPart h (region _ l),ih]
  simp only [allowed,mem_filter,possible,org,same]
  exact fun h => ⟨mem_univ _,h.2⟩

def swapTail (p : Pattern) (x : Wire) (k : ℕ) : Wire :=
  ⟨(x.val/p.rest*p.rest+k)% (16*2^44), Nat.mod_lt _ (by decide)⟩

theorem swapValue (p : Pattern) (x : Wire) (k : ℕ) (hk : k < p.rest) :
    (swapTail p x k).val = x.val/p.rest*p.rest+k := by
  have dv : p.rest ∣ 16*2^44 := dvd_mul_of_dvd_right
    (show p.rest ∣ 2^44 by rw [←p.width]; exact region _ _) _
  obtain ⟨a,ha⟩ := dv
  have h : x.val / p.rest < a := (Nat.div_lt_iff_lt_mul p.pos).mpr (by exact lt_of_lt_of_eq x.isLt (ha.trans (Nat.mul_comm _ _)))
  apply Nat.mod_eq_of_lt
  calc
    _ < x.val/p.rest*p.rest+p.rest := Nat.add_lt_add_left hk _
    _ = (x.val/p.rest+1)*p.rest := by ring
    _ ≤ a*p.rest := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_comm,←ha]

def projected (p : Pattern) (s y b : ℕ) :=
  (allowed p).filter fun x => x.val/p.rest%2049=s ∧ aligned y (x.val/2%2049) ∧ x.val%2=b

-- This syntax linter tries to unfold the full Fin (16*2^44) enumeration.
set_option linter.constructorNameAsVariable false in
theorem projectedCount (p : Pattern) (L s y b : ℕ) (hl : p.rest = 2*L) :
    (projected p s y b).card * p.rest ≤ (allowed p).card * (area (s*L) L y).card := by
  rw [←card_range p.rest,←card_product,←card_product]
  apply card_le_card_of_injOn (fun a : Wire × ℕ => (swapTail p a.1 a.2,a.1.val/2%L))
  · rintro ⟨x,k⟩ hx
    change (x,k) ∈ projected p s y b ×ˢ range p.rest at hx
    rw [mem_product] at hx
    have hh := hx.1
    have hk := hx.2
    rw [projected,mem_filter] at hh
    have ha := hh.1
    have hs := hh.2.1
    have hy := hh.2.2.1
    have hk' : k < p.rest := mem_range.mp hk
    have hp : 0 < L := by have := p.pos; omega
    change (swapTail p x k,x.val/2%L) ∈ allowed p ×ˢ area (s*L) L y
    rw [mem_product]
    refine ⟨keep p x (swapTail p x k) ?_ ha,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩⟩
    · rw [swapValue _ _ _ hk',Nat.add_comm,Nat.add_mul_div_right _ _ p.pos,Nat.div_eq_of_lt hk',zero_add]
    · change aligned y ((s*L+x.val/2%L)%2049)
      change x.val/p.rest%2049=s at hs
      rw [hl,←Nat.div_div_eq_div_mul] at hs
      rw [←hs,←Nat.mod_add_mod,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.mul_comm,Nat.div_add_mod]
      exact hy
  · rintro ⟨x,k⟩ hx ⟨z,m⟩ hz h
    change (x,k) ∈ projected p s y b ×ˢ range p.rest at hx
    rw [mem_product] at hx
    have hh := hx.1
    have hk := hx.2
    change (z,m) ∈ projected p s y b ×ˢ range p.rest at hz
    rw [mem_product] at hz
    have hj := hz.1
    have hm := hz.2
    have eq : swapTail p x k = swapTail p z m ∧ x.val/2%L=z.val/2%L := Prod.mk.inj h
    have e := congrArg Fin.val eq.1
    have hk' : k < p.rest := mem_range.mp hk
    have hm' : m < p.rest := mem_range.mp hm
    rw [swapValue _ _ _ hk',swapValue _ _ _ hm'] at e
    have a := congrArg (· / p.rest) e
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ p.pos,Nat.div_eq_of_lt hk',zero_add,
      Nat.add_comm,Nat.add_mul_div_right _ _ p.pos,Nat.div_eq_of_lt hm',zero_add] at a
    rw [a] at e
    rw [projected,mem_filter] at hh hj
    have bx : x.val%2=b := hh.2.2.2
    have bz : z.val%2=b := hj.2.2.2
    rw [hl,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at a
    have d := Nat.div_add_mod (x.val/2) L
    rw [a,eq.2,Nat.div_add_mod] at d
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Nat.add_left_cancel e)
#print axioms projectedCount
end
end Short2755.Primary.Trio.Joint
