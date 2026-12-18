import Uniform2754HighSourceOrbitNeighbors
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def counts (f : Site → ℕ) : ℕ → Site → ℕ
  | 0,x => f x
  | i+1,x => counts f i (step x false)+counts f i (step x true)

theorem counted (f : Site → ℕ) (b : Bool) (i : ℕ) (x : Site) :
    counts f i (step x b)+counts f i (step x (!b)) = counts f (i+1) x := by
  rw [counts]
  cases b <;> simp [add_comm]

theorem deckMap (A : Finset Site) (i : ℕ) :
    ((deck A i) ×ˢ (univ : Finset Bool)).image advance = deck A (i+1) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨⟨x,b⟩,m,rfl⟩ := mem_image.mp hy
    obtain ⟨a,z⟩ := mem_product.mp (mem_product.mp m).1
    have s : x.2 < 2^i := mem_range.mp z
    refine mem_product.mpr ⟨a,mem_range.mpr ?_⟩
    cases b <;> simp [advance,pow_succ] <;> omega
  rw [card_image_of_injective _ advanceInj]
  simp [deck,pow_succ,mul_assoc]

theorem countDeck (f : Site → ℕ) (A : Finset Site) (i h : ℕ) :
    (∑ d∈deck A i,counts f h (seek i d))=∑ d∈deck A (i+h),f (seek (i+h) d) := by
  induction h generalizing i with
  | zero => simp [counts]
  | succ h ih =>
    rw [show i+h.succ=i+1+h by omega,←ih (i+1),←deckMap,sum_image advanceInj.injOn,
      sum_product]
    apply sum_congr rfl
    intro d _
    rw [Fintype.sum_bool,nextSeek,nextSeek,counts,add_comm]

theorem countFrom (f : Site → ℕ) (A : Finset Site) (h : ℕ) :
    (∑ x∈A,counts f h x)=∑ d∈deck A h,f (seek h d) := by
  have w := countDeck f A 0 h
  have e (x : Site) : seek 0 (x,0)=x := by
    apply Fin.ext; simp [seek,Nat.mod_eq_of_lt x.isLt]
  unfold deck at w ⊢
  rw [sum_product] at w
  simpa [e] using w

def mark (E : Finset Site) (x : Site) : ℕ := if x∈E then 1 else 0

theorem countHits (A E : Finset Site) (h : ℕ) :
    (∑ x∈A,counts (mark E) h x)=(demand A h E).card := by
  rw [countFrom]
  simp [demand,mark]
theorem countAll (E : Finset Site) (h : ℕ) (x : Site) :
    counts (mark E) h x + counts (mark (univ \ E)) h x=2^h := by
  induction h generalizing x with
  | zero => by_cases a : x∈E <;> simp [counts,mark,a]
  | succ h ih =>
    rw [counts,counts,pow_succ]
    have a := ih (step x false)
    have b := ih (step x true)
    omega
#print axioms countHits
#print axioms countAll
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
