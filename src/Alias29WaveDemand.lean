import Alias29ContactsSource
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] (p : Tapes H)
def known (t : ℕ) := univ.filter (fun y => Joined p (46-t) t y)
def advance (d : Point × Bool) : Point := (d.1.1,2*d.1.2+d.2.toNat)
theorem advanceInj : Function.Injective advance := by
  rintro ⟨⟨x,m⟩,b⟩ ⟨⟨y,n⟩,c⟩ h
  cases b <;> cases c <;> simp [advance] at h ⊢ <;> omega
theorem nextSeek (i : ℕ) (x : Point) (b : Bool) :
    seek (i+1) (advance (x,b)) = step (seek i x) b := by
  apply Fin.ext
  simp only [step,seek,advance,pow_succ,←Nat.mul_assoc]
  omega
theorem source (t : ℕ) (A : Finset Site) (i : ℕ) (l : i+1 ≤ 11) (u : t+(i+1) ≤ 46) :
    (demand A i (known p (t+i))).card * 2 ≤
    (demand A (i+1) (known p (t+(i+1)))).card + Fintype.card H * min A.card (2^(i+1)) := by
  let S := (demand A i (known p (t+i))) ×ˢ (univ : Finset Bool)
  let a (j : H) := step (p.pos j (t+i)) (!(p.dir j (t+i)))
  let B := univ.biUnion (fun j => hits A (i+1) (a j))
  have cost : B.card ≤ Fintype.card H * min A.card (2^(i+1)) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s:=univ) (fun j _ => hitBound A (i+1) (a j) l)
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
  have z := (card_le_card v).trans (card_union_le _ _)
  rw [card_image_of_injective _ advanceInj,show S.card = _ from card_product _ _,card_univ,Fintype.card_bool] at z
  exact z.trans (Nat.add_le_add_left cost _)
#print axioms source
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
