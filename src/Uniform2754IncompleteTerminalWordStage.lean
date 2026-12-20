import Uniform2754IncompleteTerminalStageFamily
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
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (wordKernel)
variable {R : Roots} {B a w : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

structure WordData (B : ℕ) (bs : List Bool) (w : ℕ) (paid : Bool) (K S U : Finset (Fin n))
    (x : Fin n → Choice) (e : Shape n) (V H : Finset (Fin n)) (M : ℕ) : Prop where
  arrivals : V ⊆ S
  repairs : H ⊆ S \ V
  mem : legal K V paid x
  off : supported (K ∪ V) x
  mask : M < 16
  state : maskState (K ∪ V) x M
  rows : coveredRows B bs w U e (failedSlots M) H

theorem liveLe (K V : Finset (Fin n)) (x : Fin n → Choice) :
    (liveSet (K ∪ V) x).card ≤ V.card + K.card := by
  rw [Nat.add_comm]
  exact (card_filter_le ..).trans (card_union_le _ _)

theorem wordStage (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B) (hw : B ≤ w)
    (stop : w+4 ≤ 44) (cost : Enough rho) (bs : List Bool) (paid guard : Bool)
    (K S U : Finset (Fin n)) (small : n ≤ 28) (dis : Disjoint K S)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset X) (x : X → Fin n → Choice) (E : X → Shape n)
    (V H : X → Finset (Fin n)) (M : X → ℕ)
    (data : ∀ t ∈ A, WordData B bs w paid K S U (x t) (E t) (V t) (H t) (M t))
    (F : FoldState → ℚ≥0) (g : X → ℚ) (pos : ∀ t ∈ A, 0 ≤ g t)
    (rest : ∀ D ⊆ A, ∀ v h y, (∀ t ∈ D, V t = v ∧ H t = h ∧ x t = y) →
      (∀ t ∈ D, ∀ z ∈ D, rolesAt h (E t) = rolesAt h (E z)) →
      ∑ t ∈ D, g t ≤ residual S U v h *
        (F (endState (liveSet (K ∪ v) y) ((S \ v) \ h) U) : ℚ)) :
    let p := rates R a U.card 0
    ∑ t ∈ A, runBill p (w-B) K (V t) U (x t) * (rowFee p (H t) U (E t) * g t) ≤
      factor S.card (S ∩ U).card *
        (wordKernel (block rho p (w-B) guard paid) F (endState K S U) : ℚ) := by
  intro p
  let P := fun t m i v h => M t = m ∧ (liveSet (K ∪ V t) (x t)).card = i ∧
    V t = v ∧ H t = h
  apply stageBound _ rfl F K S U small dis A _ (fun t ht =>
    mul_nonneg (runBillNN ..) (mul_nonneg (rowFeeNN ..) (pos t ht))) P
  · exact fun t _ => ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩
  · rintro t ht _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    have z := data t ht
    exact ⟨z.arrivals,z.repairs,z.mask,liveLe ..⟩
  intro m i v h D sub ht
  rcases D.eq_empty_or_nonempty with rfl | ⟨t,mem⟩
  · rw [sum_empty,localBill]
    exact mul_nonneg (mul_nonneg (mul_nonneg (factorNN ..) (by positivity))
      (mul_nonneg (factorNN ..) (by positivity))) (mul_nonneg (factorNN ..) (by positivity))
  have facts (z) (hz : z ∈ D) : WordData B bs w paid K S U (x z) (E z) v h m := by
    obtain ⟨e,_,f,l⟩ := ht z hz
    rw [←e,←f,←l]
    exact data z (sub hz)
  have live (z) (hz : z ∈ D) : (liveSet (K ∪ v) (x z)).card = i := by
    rw [←(ht z hz).2.2.1]
    exact (ht z hz).2.1
  refine le_trans (le_of_eq (sum_congr rfl (g:=fun z =>
    runBill p (w-B) K v U (x z) * (rowFee p h U (E z) * g z)) ?_)) ?_
  · intro z hz
    rw [(ht z hz).2.2.1,(ht z hz).2.2.2]
  apply stageFamily ok ha lo hw stop cost bs paid guard K S U v h
    (dis.mono_right (facts t mem).arrivals) hr m i D x E
    (fun z hz => ⟨(facts z hz).mem,(facts z hz).off⟩)
    (fun z hz => ⟨(facts z hz).state,live z hz⟩) (fun z hz => (facts z hz).rows)
    F g (fun z hz => pos z (sub hz))
  intro C cd same eq
  rcases C.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · rw [sum_empty]
    exact mul_nonneg (factorNN ..) (by positivity)
  rw [←live z (cd hz)]
  exact rest C (cd.trans sub) v h (x z) (fun j hj =>
    ⟨(ht j (cd hj)).2.2.1,(ht j (cd hj)).2.2.2,same j hj z hz⟩) eq

#print axioms wordStage
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
