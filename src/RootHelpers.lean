import RootDigest
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000
variable {U n r D : ℕ} (cfg : Config U n r D)

-- All digests at a given carry and position form a rectangular fiber.
abbrev Draw := Packet × Fiber
def drawAt (z : Residue) (l : Location) (x : Draw) : Digest :=
  fixed z (acceptSplit.symm (l,x))

theorem atAccepted (z : Residue) (l : Location) (x : Draw) :
    drawAt z l x ∈ Set.range (fixed z) :=
  ⟨acceptSplit.symm (l,x),rfl⟩

theorem covers (z : Residue) (i : Digest) (hi : i ∈ Set.range (fixed z)) :
    ∃ l x, drawAt z l x = i := by
  obtain ⟨a,rfl⟩ := hi
  exact ⟨(acceptSplit a).1,(acceptSplit a).2,
    congrArg (fixed z) (acceptSplit.symm_apply_apply a)⟩

theorem onlyAt (z : Residue) (l j : Location) (x y : Draw)
    (h : drawAt z l x = drawAt z j y) : l = j ∧ x = y := by
  unfold drawAt at h
  have he : (l,x) = (j,y) := acceptSplit.symm.injective ((fixed z).injective h)
  exact Prod.mk.inj he

def history (q : ℕ) : (Fin q → Draw) ≃ (Fin q → Routed U n r D) × (Fin q → Fiber) :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Packet) (fun _ => Fiber)).trans
    (Equiv.prodCongr (helpers cfg q) (Equiv.refl _))

theorem projected {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    umean (A × B) (fun x => f x.1) = umean A f := by
  rw [umean_prod]
  simp only [umean_const]

theorem exactHistory (q : ℕ) (g : (Fin q → Routed U n r D) → ℚ) :
    umean (Fin q → Draw) (fun H => g (fun i => decode cfg (H i).1)) =
      umean (Fin q → Routed U n r D) g := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  exact (average (history cfg q) (fun h => g h.1)).trans (projected g)

-- The mask can inspect the entire ordered list including all ignored fields.
-- Its denominator is the full product. This does not condition on success.
theorem thinned (q : ℕ) (mask : (Fin q → Draw) → Bool)
    (g : (Fin q → Routed U n r D) → ℚ) (nn : ∀ h, 0 ≤ g h) :
    umean (Fin q → Draw) (fun H =>
      if mask H then g (fun i => decode cfg (H i).1) else 0) ≤
      umean (Fin q → Routed U n r D) g := by
  apply le_trans _ (exactHistory cfg q g).le
  apply umean_mono
  intro H
  split
  · exact le_rfl
  · exact nn _

-- Pointwise history cap in the form required for a weighted cell.
open scoped Classical in
theorem fiberBound (q : ℕ) (mask : (Fin q → Draw) → Bool)
    (h : Fin q → Routed U n r D) (w : ℚ) (hw : 0 ≤ w) :
    (∑ H : Fin q → Draw,
      if mask H = true ∧ (fun i => decode cfg (H i).1) = h
      then w / Fintype.card (Fin q → Draw) else 0) ≤
        w / Fintype.card (Fin q → Routed U n r D) := by
  have f := thinned cfg q mask (fun x => if x = h then w else 0)
    (fun x => by split <;> first | exact hw | exact le_rfl)
  unfold umean at f
  simpa only [← ite_and,Finset.sum_ite_eq',mem_univ,if_true,Finset.sum_div,ite_div,zero_div] using f
theorem drawCap (S : Finset Draw) (P : Finset (Fin 2049 × Fin 4))
    (incl : ∀ c ∈ S, profileKey Trace.rootLanding (decode cfg c.1) ∈ P) :
    S.card * 8192 ≤ P.card * Fintype.card Draw := by
  let R := S.image Prod.fst
  have h := cap cfg R P (by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact incl c hc)
  have bound := Short2755.Primary.HistoryPay.product S R Prod.fst Prod.snd
    (fun c hc => mem_image_of_mem _ hc) (fun _ _ e f => Prod.ext e f)
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_right 8192 bound).trans
  rw [Nat.mul_right_comm,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h
#print axioms drawCap
#print axioms atAccepted
#print axioms covers
#print axioms onlyAt
#print axioms exactHistory
#print axioms thinned
#print axioms fiberBound
end Placement.Decode
