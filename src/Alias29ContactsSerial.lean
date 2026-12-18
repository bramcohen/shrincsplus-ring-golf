import Alias29ContactsPhysical

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def lower (i : Key) := univ.filter (fun j : Key => j < i)
def offset (i : Key) := ∑ j ∈ lower i, weight j

theorem stepOffset (i : Key) :
    offset i + weight i = ∑ j ∈ insert i (lower i), weight j := by
  rw [sum_insert (by simp [lower]),add_comm];rfl

theorem nextOffset {i j : Key} (h : i < j) : offset i + weight i ≤ offset j := by
  rw [stepOffset]
  apply sum_le_sum_of_subset
  intro k hk
  rcases mem_insert.mp hk with rfl|m
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp m).2 h⟩

theorem endOffset (i : Key) : offset i + weight i ≤ 255 := by
  rw [stepOffset,←size,←sumTotal]
  exact sum_le_sum_of_subset (subset_univ _)

def rankIndex (r : Rank) : Fin 255 :=
  ⟨offset r.1 + r.2.val,(Nat.add_lt_add_left r.2.isLt _).trans_le (endOffset _)⟩

theorem increasing (a b : Rank) (h : a.1 < b.1) : rankIndex a < rankIndex b :=
  (Nat.add_lt_add_left a.2.isLt _).trans_le
    ((nextOffset h).trans (Nat.le_add_right _ b.2.val))

theorem rankUnique : Function.Injective rankIndex := by
  intro a b eq
  have key : a.1=b.1 := by
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact False.elim ((increasing a b h).ne eq)
    · exact h
    · exact False.elim ((increasing b a h).ne eq.symm)
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  change i=k at key
  subst k
  have e : offset i+j.val = offset i+l.val := congrArg Fin.val eq
  rw [Fin.ext (Nat.add_left_cancel e)]

def rankEquiv : Rank ≃ Fin 255 :=
  Equiv.ofBijective rankIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankUnique,by rw [cardRank,Fintype.card_fin]⟩)

theorem decodeIff (r : Fin 255) (i : Key) :
    (rankEquiv.symm r).1=i ↔ offset i ≤ r.val ∧ r.val < offset i+weight i := by
  let a := rankEquiv.symm r
  have e : offset a.1+a.2.val = r.val := congrArg Fin.val (rankEquiv.apply_symm_apply r)
  change a.1=i ↔ _
  constructor
  · rintro rfl
    exact ⟨e ▸ Nat.le_add_right _ _, e ▸ Nat.add_lt_add_left a.2.isLt _⟩
  · rintro ⟨lo,hi⟩
    have u := a.2.isLt
    rcases lt_trichotomy a.1 i with h|h|h
    · have t := nextOffset h;omega
    · exact h
    · have t := nextOffset h;omega

def columnEquiv : Column ≃ Bool × Bool × Fin 255 :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) rankEquiv)

theorem sumSerial (f : Column → ℚ) :
    (∑ i,f i) = ∑ j, f (columnEquiv.symm j) :=
  (Equiv.sum_comp columnEquiv.symm f).symm

#print axioms decodeIff
#print axioms sumSerial
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
