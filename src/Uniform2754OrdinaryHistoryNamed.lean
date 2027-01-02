import Uniform2754OrdinaryHistoryThreeCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

section
theorem align {A B : Type} [DecidableEq A] [DecidableEq B] (f g : A ↪ B) (s : Finset A) :
    ∃ e : Equiv.Perm B,∀ i ∈ s,e (f i) = g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (f i)) (g i)),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Equiv.swap_apply_left _ _
    have ne : j ≠ i := by rintro rfl;contradiction
    have a : e (f j) ≠ e (f i) := fun h => ne (f.injective (e.injective h))
    have b : e (f j) ≠ g i := fun h => ne (g.injective ((he j hj).symm.trans h))
    exact (Equiv.swap_apply_of_ne_of_ne a b).trans (he j hj)

variable {n : ℕ} {k : Fin 3} {a b : Bucket n} {r : Ticket}

theorem transferable (h : ∀ i,∃ l,b l=a i) (j : ℕ) (k : Fin 3) (r : Ticket) :
    (Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) j →
      Direct (Event.tapes k b) (Event.path k r) (Event.digits ∘ b) (Event.digits r) j) ∧
    (Immediate (Event.tapes k a) (Event.path k r) j → Immediate (Event.tapes k b) (Event.path k r) j) := by
  constructor
  · rintro (⟨i,e⟩|⟨i,e,u⟩) <;> obtain ⟨l,v⟩ := h i
    · exact Or.inl ⟨l,by simp only [Event.tapes,v];exact e⟩
    exact Or.inr ⟨l,by simp only [Event.tapes,v];exact e,
      by simp only [Function.comp_apply,v];exact u⟩
  intro p x
  obtain ⟨i,e⟩ := p x
  obtain ⟨l,v⟩ := h i
  exact ⟨l,by simp only [Event.tapes,v];exact e⟩

theorem transportFull {j : ℕ} (h : ∀ i,∃ l,b l=a i) (g : ∀ i,∃ l,a l=b i)
    (e : fullAt j k n a r) : fullAt j k n b r := by
  obtain ⟨⟨⟨u,v⟩,lt,nd,ni,p⟩,t⟩ := e
  have guard : Guard (Event.terminal k ∘ b) (Event.terminal k r) :=
    (Event.monotone k a b r h ⟨fun i l => Or.inl (u i l),v⟩).2
  refine ⟨⟨⟨?_,guard⟩,lt,mt (transferable g j k r).1 nd,mt (transferable g j k r).2 ni,?_⟩,?_⟩
  · intro i hi
    rcases u i hi with q|⟨x,m,d⟩
    · exact Or.inl (Event.joined_mono k a b h _ _ _ q)
    obtain ⟨y,f⟩ := h x
    exact Or.inr ⟨y,by simp only [Event.tapes,f];exact m,
      by simp only [Function.comp_apply,f];exact d⟩
  · intro i hi
    exact Or.imp (transferable h i k r).1 (transferable h i k r).2 (p i hi)
  intro z lo hi
  obtain ⟨i,m,x,u,⟨l,v,w⟩,q⟩ := t z lo hi
  obtain ⟨y,f⟩ := h u
  exact ⟨i,m,x,y,⟨l,v,by simp only [Event.tapes,f];exact w⟩,q⟩

theorem fullPerm (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (e : Equiv.Perm (Fin n)) :
    fullAt j k n (a ∘ e) r ↔ fullAt j k n a r := by
  have f (i) : ∃ l,a l=(a ∘ e) i := ⟨e i,rfl⟩
  have g (i) : ∃ l,(a ∘ e) l=a i := ⟨e.symm i,by simp⟩
  exact ⟨transportFull f g,transportFull g f⟩
end

variable {n : ℕ}

def pinCost (j : ℕ) (k : Fin 3) (v : Names n) :=
  avg fun a : Bucket n => Load.unitCap k *
    avg (fun r : Ticket => Masks.ind (pins j k a r v))

theorem sameCost (j : ℕ) (k : Fin 3) (s : Fin 3) (f g : Fin 3 ↪ Fin n) :
    pinCost j k (s,f) = pinCost j k (s,g) := by
  obtain ⟨e,u⟩ := align g f univ
  have he (i) : e (g i) = f i := u i (mem_univ i)
  have v (a : Bucket n) (r : Ticket) :
      pins j k (a ∘ e) r (s,g) ↔ pins j k a r (s,f) := by
    simp only [pins,fullPerm,FrameOf.marker,Event.tapes,Function.comp_apply,he]
  unfold pinCost avg
  apply congrArg (fun w : ℚ => w/Fintype.card (Bucket n))
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ticket)) _ _ fun a => ?_
  change _ = Load.unitCap k * ((∑ r : Ticket, Masks.ind (pins j k (a ∘ e) r (s,g))) / _)
  simp_rw [v]

theorem fixedThree (j : ℕ) (k : Fin 3) (g : Fin 3 ↪ Fin n) :
    occurrenceCost (shape j 3) k n ≤
      (n.descFactorial 3:ℚ) * ∑ s : Fin 3,pinCost j k (s,g) := by
  apply (namedCost j k n).trans
  change (∑ v : Names n,pinCost j k v) ≤ _
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro s _
  apply le_of_eq
  apply Eq.trans (b:=∑ _ : Fin 3 ↪ Fin n,pinCost j k (s,g))
  · exact sum_congr rfl (fun f _ => sameCost j k s f g)
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
