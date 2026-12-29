import Uniform2752InteriorBandEncoding

/-! Number the first contacts by charging the large sites first,
then the small sites in date order. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.Encoding
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {J M : Finset ι} {n k : ℕ} (e : Encoding ι J n)
  (len : k ≤ n) (p : Fin k → Marker) (rank : ι → ℕ)

def Ranked : Prop :=
  ∀ i : Fin n × Marker, ∀ m : Fin (n+1), ∀ r : Fin n, rank (e.tag (i,m,r)) = m.val+r.val

theorem rank_index (h : e.Ranked rank) (bd : M.card ≤ n) (i : Fin k) :
    rank (e.index len M p i) = M.card + (ByDate.order (fun j => (p j).1.val) i).val := by
  unfold index
  rw [h]
  simp [min_eq_left bd]

theorem rank_before (h : e.Ranked rank) (bd : M.card ≤ n) {i j : Fin k}
    (lt : (p i).1.val < (p j).1.val) :
    rank (e.index len M p i) < rank (e.index len M p j) := by
  rw [e.rank_index len p rank h bd,e.rank_index len p rank h bd]
  exact Nat.add_lt_add_left (ByDate.sorted (fun j => (p j).1.val) i j lt) _

theorem number (h : e.Ranked rank) (sub : M ⊆ J) (bd : M.card ≤ n)
    (fixed : Set.BijOn rank M (range M.card)) :
    Set.BijOn rank (e.mon len M p) (range (e.mon len M p).card) := by
  let d := ByDate.order (fun j => (p j).1.val)
  have num (i : Fin k) : rank (e.index len M p i) = M.card + (d i).val :=
    e.rank_index len p rank h bd i
  have lt (a : ι) (ha : a ∈ M) : rank a < M.card := mem_range.mp (fixed.1 ha)
  have size : (e.mon len M p).card = M.card + k := by
    have eq := card_inter_add_card_sdiff (e.mon len M p) J
    rw [e.common len sub p,e.tail len sub p,card_image_of_injective _ (e.index_inj len p),
      card_univ,Fintype.card_fin] at eq
    exact eq.symm
  rw [size]
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply mem_range.mpr
    rcases mem_union.mp ha with ha|ha
    · exact (lt a ha).trans_le (Nat.le_add_right _ _)
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [num]
    exact Nat.add_lt_add_left (d i).isLt _
  · intro a ha b hb eq
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact fixed.2.1 ha hb eq
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [num] at eq
      have := lt a ha
      omega
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      rw [num] at eq
      have := lt b hb
      omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [num,num] at eq
    exact congrArg _ (d.injective (Fin.ext (Nat.add_left_cancel eq)))
  intro z hz
  have upper := mem_range.mp hz
  by_cases lo : z < M.card
  · obtain ⟨a,ha,eq⟩ := fixed.2.2 (mem_range.mpr lo)
    exact ⟨a,mem_union_left _ ha,eq⟩
  let i := d.symm ⟨z-M.card,by omega⟩
  refine ⟨e.index len M p i,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),?_⟩
  rw [num]
  simp only [i,Equiv.apply_symm_apply]
  omega

#print axioms number
#print axioms rank_before
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.Encoding
