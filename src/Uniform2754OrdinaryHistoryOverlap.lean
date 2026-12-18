import Uniform2754OrdinaryHistoryAgeCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]

/-- D are early tickets, E late tickets on the common pool N.
    F are late tickets assigned from the word-7 releases W.
    U comprises the early tickets paying for reuse. B are the late matches. -/
abbrev Layout (U : Finset D) (B : Finset E) (F N W : Type) :=
  (B ↪ U) × ((D ⊕ ↥(Bᶜ)) ↪ N) × (F ↪ W)

abbrev All (U : Finset D) (E F N W : Type) [Fintype E] [DecidableEq E] (r : ℕ) :=
  Σ B : ↥(powersetCard r (univ : Finset E)), Layout U B.val F N W

omit [DecidableEq D] in
theorem layoutCount (U : Finset D) (E F N W : Type)
    [Fintype E] [Fintype F] [Fintype N] [Fintype W] [DecidableEq E] [DecidableEq N]
    [DecidableEq W] (r : ℕ) :
    Fintype.card (All U E F N W r) =
      U.card.choose r * (Fintype.card E).descFactorial r *
      (Fintype.card N).descFactorial (Fintype.card D + (Fintype.card E - r)) *
      (Fintype.card W).descFactorial (Fintype.card F) := by
  unfold All
  rw [Fintype.card_sigma]
  let k := U.card.descFactorial r *
    ((Fintype.card N).descFactorial (Fintype.card D + (Fintype.card E - r)) *
      (Fintype.card W).descFactorial (Fintype.card F))
  have h (B : ↥(powersetCard r (univ : Finset E))) :
      Fintype.card (Layout U B.val F N W) = k := by
    have z := (mem_powersetCard.mp B.property).2
    unfold Layout
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_embedding_eq,
      Fintype.card_embedding_eq,Fintype.card_embedding_eq,Fintype.card_sum,
      Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,card_compl,z]
  rw [sum_congr rfl (fun B _ => h B),sum_const,card_univ,Fintype.card_coe,card_powersetCard,
    card_univ,smul_eq_mul]
  dsimp [k]
  rw [Nat.descFactorial_eq_factorial_mul_choose U.card r,
    Nat.descFactorial_eq_factorial_mul_choose (Fintype.card E) r]
  ring

section
variable {U : Finset D} {B : Finset E}
def decode (U : Finset D) (B : Finset E) (p : Layout U B F N W) :
    (D → N) × (E → N) × (F → W) :=
  (fun d => p.2.1 (.inl d),
    fun e => if he : e ∈ B then p.2.1 (.inl (p.1 ⟨e,he⟩).val)
      else p.2.1 (.inr ⟨e,mem_compl.mpr he⟩),p.2.2)

omit [Fintype D] [Fintype F] [Fintype W] [Fintype N] [DecidableEq F] [DecidableEq N] [DecidableEq W] [DecidableEq D] in
theorem realize (x : D ↪ N) (y : E ↪ N) (z : F ↪ W)
    (may : ∀ e d,y e=x d → d ∈ U)
    (matchSet : ∀ e,e ∈ B ↔ ∃ d,y e=x d) :
    ∃ p : Layout U B F N W,decode U B p = (⇑x,⇑y,⇑z) := by
  have h (e : B) := (matchSet e.val).mp e.property
  choose d hd using h
  let b : B ↪ U :=
    ⟨fun e => ⟨d e,may _ _ (hd e)⟩,by
      intro e f eq
      apply Subtype.ext
      apply y.injective
      have same : d e=d f := congrArg Subtype.val eq
      rw [hd e,hd f,same]⟩
  let a : (D ⊕ ↥(Bᶜ)) ↪ N :=
    ⟨Sum.elim x (fun e => y e.val),by
      rintro (j|j) (k|k) h
      · exact congrArg Sum.inl (x.injective h)
      · exact False.elim ((mem_compl.mp k.property) ((matchSet _).mpr ⟨j,h.symm⟩))
      · exact False.elim ((mem_compl.mp j.property) ((matchSet _).mpr ⟨k,h⟩))
      · exact congrArg Sum.inr (Subtype.ext (y.injective h))⟩
  refine ⟨(b,a,z),?_⟩
  unfold decode
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext e
  dsimp only
  split
  · rename_i he
    exact (hd ⟨e,he⟩).symm
  rfl
end


omit [DecidableEq D] [DecidableEq F] in
theorem overlapBound (U : Finset D) (r : ℕ)
    (s : Finset ((D ↪ N) × (E ↪ N) × (F ↪ W)))
    (may : ∀ p ∈ s,∀ e d,p.2.1 e=p.1 d → d ∈ U)
    (count : ∀ p ∈ s,(univ.filter fun e => ∃ d,p.2.1 e=p.1 d).card=r) :
    s.card ≤ U.card.choose r * (Fintype.card E).descFactorial r *
      (Fintype.card N).descFactorial (Fintype.card D + (Fintype.card E - r)) *
      (Fintype.card W).descFactorial (Fintype.card F) := by
  rw [← layoutCount, ← Fintype.card_coe]
  have h (p : s) : ∃ a : All U E F N W r,
      decode U a.1.val a.2 = (⇑p.val.1,⇑p.val.2.1,⇑p.val.2.2) := by
    let B := univ.filter fun e => ∃ d,p.val.2.1 e=p.val.1 d
    have hb : B ∈ powersetCard r univ := mem_powersetCard.mpr
      ⟨subset_univ _,count p.val p.property⟩
    obtain ⟨a,ha⟩ := realize (B:=B) p.val.1 p.val.2.1 p.val.2.2 (may _ p.property)
      (by intro e;simp [B])
    exact ⟨⟨⟨B,hb⟩,a⟩,ha⟩
  choose f hf using h
  apply Fintype.card_le_of_injective f
  intro p q eq
  have k := (hf p).symm.trans ((congrArg (fun a : All U E F N W r =>
    decode U a.1.val a.2) eq).trans (hf q))
  simp only [Prod.mk.injEq] at k
  exact Subtype.ext (Prod.ext (Function.Embedding.ext fun i => congrFun k.1 i)
    (Prod.ext (Function.Embedding.ext fun i => congrFun k.2.1 i)
      (Function.Embedding.ext fun i => congrFun k.2.2 i)))

#print axioms overlapBound
#print axioms layoutCount
#print axioms realize
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
