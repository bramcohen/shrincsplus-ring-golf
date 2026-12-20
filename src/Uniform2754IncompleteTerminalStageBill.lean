import Uniform2754IncompleteTerminalStepCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (WordBlock wordKernel)
variable {X : Type}

def localBill (B : WordBlock) (F : FoldState → ℚ≥0) (K S U : Finset (Fin n))
    (m i : ℕ) (V H : Finset (Fin n)) :=
  (factor V.card (V ∩ U).card * (B.table K.card V.card m i (V ∩ U).card : ℚ)) *
  (factor H.card (H ∩ U).card *
    (_root_.Uniform2754.IncompleteEndFold.repair B.rho B.price B.cap B.b m H.card (H ∩ U).card : ℚ)) *
  (residual S U V H * (F ⟨i,((S \ V) \ H).card,(((S \ V) \ H) ∩ U).card⟩ : ℚ))

theorem stageBillEq (B : WordBlock) (cap : B.cap = 28) (F : FoldState → ℚ≥0)
    {K S V H : Finset (Fin n)} (U : Finset (Fin n)) (small : n ≤ 28)
    (dis : Disjoint K S) (a : V ⊆ S) (b : H ⊆ S \ V) {m i : ℕ}
    (mask : m < 16) (live : i ≤ V.card + K.card) :
    stageBill B F K S U (stageKey U m i V H) = localBill B F K S U m i V H := by
  have ok := (limits small dis a b U mask live).2
  rw [←cap] at ok
  rw [stageKey,stageBill,stepEq _ _ _ _ _ _ _ _ _ ok,localBill,
    (splitRest a b U).1,(splitRest a b U).2]
  simp only [endState,NNRat.cast_mul]
  ring

theorem stageBound (B : WordBlock) (cap : B.cap = 28) (F : FoldState → ℚ≥0)
    (K S U : Finset (Fin n)) (small : n ≤ 28) (dis : Disjoint K S)
    (A : Finset X) (f : X → ℚ) (nn : ∀ x ∈ A, 0 ≤ f x)
    (P : X → ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → Prop)
    (cov : ∀ x ∈ A, ∃ m i V H, P x m i V H)
    (valid : ∀ x ∈ A, ∀ m i V H, P x m i V H →
      V ⊆ S ∧ H ⊆ S \ V ∧ m < 16 ∧ i ≤ V.card + K.card)
    (bound : ∀ m i V H, ∀ D ⊆ A, (∀ x ∈ D, P x m i V H) →
      ∑ x ∈ D, f x ≤ localBill B F K S U m i V H) :
    ∑ x ∈ A, f x ≤ factor S.card (S ∩ U).card *
      (wordKernel B F (endState K S U) : ℚ) := by
  refine le_trans ?_ (stageSum B cap F K S U)
  apply chargeCover A _ _ _ (fun x z => ∃ m i V H,
    z = stageKey U m i V H ∧ P x m i V H) nn
  · intro x hx
    obtain ⟨m,i,V,H,h⟩ := cov x hx
    obtain ⟨a,b,mask,live⟩ := valid x hx m i V H h
    exact ⟨_,stageKeyMem U small dis a b mask live,m,i,V,H,rfl,h⟩
  intro z _ D sub h
  rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rcases z with ⟨⟨m,v,i,t,r,d⟩,V,H⟩
    rw [sum_empty,stageBill]
    exact mul_nonneg (mul_nonneg (mul_nonneg (factorNN ..) (factorNN ..))
      (factorNN ..)) (by positivity)
  obtain ⟨m,i,V,H,rfl,hp⟩ := h x hx
  obtain ⟨a,b,mask,live⟩ := valid x (sub hx) m i V H hp
  rw [stageBillEq B cap F U small dis a b mask live]
  apply bound _ _ _ _ D sub
  intro y hy
  obtain ⟨m',i',V',H',e,q⟩ := h y hy
  have l : m = m' := congrArg (fun z : StageKey n => z.1.1) e
  have t : i = i' := congrArg (fun z : StageKey n => z.1.2.2.1) e
  have v : V = V' := congrArg (fun z : StageKey n => z.2.1) e
  have w : H = H' := congrArg (fun z : StageKey n => z.2.2) e
  rwa [l,t,v,w]

#print axioms stageBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
