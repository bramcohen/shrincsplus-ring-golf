import Alias29ContactsRanks
import Alias29ContactsScalar

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

theorem sumTotal (f : Key → ℕ) : (∑ i,f i) = total f := by
  rw [total, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem cardRank : Fintype.card Rank=255 := by
  simp only [Rank,Fintype.card_sigma,Fintype.card_fin]
  exact (sumTotal weight).trans size

theorem cardColumn : Fintype.card Column=1020 := by
  rw [Fintype.card_prod,Fintype.card_prod,cardRank]
  decide

instance : Nonempty Column := Fintype.card_pos_iff.mp (by rw [cardColumn];decide)

def word (i : Key) : GuardWord :=
  ⟨first i,second i,third i,(valid i).1,(valid i).2.1,(valid i).2.2⟩
def realize (x : Site) (a : Column) : End := ⟨x,a.1,a.2.1,word a.2.2.1⟩

theorem matchGuard (x : Site) (a b : Column) :
    Guard (fun _ : Unit => realize x a) (realize x b) ↔
      a.1=b.1 ∧ a.2.2.1=b.2.2.1 ∧ (a.2.1=b.2.1 ∨ b.2.2.1=special) := by
  constructor
  · rintro ⟨⟨_,s⟩,⟨_,t⟩,r⟩
    obtain ⟨_,u,w,v⟩ := singletonGuard s t (by simpa using r)
    have h : a.2.2.1=b.2.2.1 := unique (congrArg GuardWord.a w) (congrArg GuardWord.b w)
    exact ⟨u,h,v.imp_right (fun e => h.symm.trans ((special_iff _).mp e))⟩
  · rcases a with ⟨u,v,i,j⟩
    rcases b with ⟨u',v',i',j'⟩
    change u=u' ∧ i=i' ∧ (v=v' ∨ i'=special) → _
    rintro ⟨rfl,rfl,e⟩
    refine ⟨⟨(),?_⟩,⟨(),?_⟩,Or.inl ⟨(),Or.inr ⟨rfl,le_refl _⟩⟩⟩
    · by_cases k : v=v'
      · subst v'; exact Or.inr ⟨rfl,le_refl _⟩
      · left; cases v <;> cases v' <;> first | rfl | contradiction
    · by_cases k : v=v'
      · subst v'; exact Or.inl ⟨rfl,le_refl _⟩
      · have z := (special_iff i).mpr (e.resolve_left k)
        refine Or.inr ⟨?_,z.2.1,z.2.2⟩
        cases v <;> cases v' <;> first | rfl | contradiction

def tally (x : Site) (a : Column) : ℕ :=
  ∑ b : Column, if Guard (fun _ : Unit => realize x a) (realize x b) then 1 else 0

theorem tallyHits (x : Site) (a : Column) : tally x a = hits a.2.2.1 := by
  unfold tally
  simp_rw [matchGuard]
  rw [Fintype.sum_prod_type]
  have inner (u v : Bool) :
      (∑ r : Rank, if a.1=u ∧ a.2.2.1=r.1 ∧ (a.2.1=v ∨ r.1=special) then 1 else 0) =
      if a.1=u ∧ (a.2.1=v ∨ a.2.2.1=special) then weight a.2.2.1 else 0 := by
    rw [Fintype.sum_sigma]
    rw [sum_eq_single a.2.2.1]
    · split <;> simp_all
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
  simp_rw [Fintype.sum_prod_type,inner]
  simp only [Fintype.sum_bool]
  by_cases h : a.2.2.1=special <;> cases e : a.1 <;> cases f : a.2.1 <;>
    simp [hits,h,mul_two]

theorem powers (x : Site) (d : ℕ) :
    (∑ a : Column, (tally x a)^d) = 4 * total (fun i => weight i * (hits i)^d) := by
  simp_rw [tallyHits,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [← sumTotal]
  simp [sum_const]
  ring

theorem firstCharge (x : Site) : (∑ a, tally x a) = 2320 := by
  simpa using (powers x 1).trans (by simpa using singles)
theorem secondCharge (x : Site) : (∑ a, (tally x a)^2) = 5640 := by rw [powers];exact doubles

#print axioms firstCharge
#print axioms secondCharge
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
