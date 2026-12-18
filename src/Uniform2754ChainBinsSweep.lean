import Uniform2754ChainBinsEnd
import Uniform2754ChainHistoryCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
  {u : ℕ} {p : X → Path} {key : X → Fin u} {v : Word44}
  {g : H → Paired.Status} {r : H → Run}

omit [DecidableEq X] [DecidableEq H] in
theorem rowSum {A : Type} (I : Finset A) (b i : ℕ) (z : H → Fin (radix b))
    (V : A → ℕ → ℚ) :
    ∑ a ∈ I, row b r z i (V a) = row b r z i (fun j => ∑ a ∈ I, V a j) := by
  unfold row
  split_ifs
  · rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]

omit [DecidableEq H] in
theorem rowMul (b i : ℕ) (z : H → Fin (radix b)) (c : ℚ) (V : ℕ → ℚ) :
    row b r z i (fun j => c*V j) = c*row b r z i V := by
  unfold row
  split
  · ring
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

omit [DecidableEq H] in
theorem rowPos (b i : ℕ) (z : H → Fin (radix b)) (V : ℕ → ℚ) (nz : ∀ j, 0 ≤ V j) :
    0 ≤ row b r z i V := by
  unfold row
  split
  · exact mul_nonneg (by positivity) (nz _)
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (nz _)

def bill (p : X → Path) (v : Word44) (U : (H → X) → Terms) (b : Fin 11) (i : ℕ)
    (a : H → X) (z : H → Fin (radix b.val)) :=
  debit (p ∘ a) v b i z (U a).m (U a).d (U a).x

omit [DecidableEq X] in
theorem fiber (I : Finset (H → X)) (U : (H → X) → Terms) (b : Fin 11) (i : ℕ)
    (z : H → Fin (radix b.val)) (c : ℚ) (V : ℕ → ℚ)
    (m : ∀ a ∈ I, ∀ j, Models (p (a j)) (fromRoute v) (4*b.val) (r j))
    (hb : ∀ j ≤ 65, ∑ a ∈ I, value p v U a (b.val+1) j ≤ c*V j) :
    ∑ a ∈ I, bill p v U b i a z ≤ c*row b.val r z i V := by
  refine le_trans (sum_le_sum (s:=I) (fun a ha =>
    debitRow (p:=p ∘ a) (v:=v) (b:=b) (r:=r) (m a ha) (U a).hm (U a).hd (U a).hx z i)) ?_
  rw [rowSum,←rowMul]
  exact rowMono _ _ _ _ _ _ hb

abbrev Table (H : Type) := (H → Kind) → ℕ → ℚ
def billRow (u b : ℕ) (w : Path) (g : H → Paired.Status) (G : Table H) (i : ℕ) :=
  (∑ k : Paired.Choices g u b (Paired.flipWord w (4*b)) (fun _ => none), ∑ z : H → Fin (radix b),
    let r := Paired.picked k
    (∏ j, Paired.ChainHistory.price (g j) u b (r j)) *
      row b (fun j => (r j).run) z i (G (fun j => stepKind (kind b (g j)) (r j)))) /
    (radix b:ℚ)^Fintype.card H

def Good (p : X → Path) (key : X → Fin u) (v : Word44) (U : (H → X) → Terms)
    (b : ℕ) (F : Table H) := ∀ {g : H → Paired.Status} (S : H → Finset X) (M : H → ℚ),
    (∀ j, Paired.History p key (fromRoute v) (S j) b (M j) (g j)) →
    (∀ j, Paired.ChainHistory.ordinary (g j)) →
    ∀ i, i ≤ 65 → ∑ a ∈ Fintype.piFinset S, value p v U a b i ≤
      (∏ j, M j)*F (fun j => kind b (g j)) i

def Step (p : X → Path) (key : X → Fin u) (v : Word44) (b : ℕ) (F G : Table H) :=
  ∀ {g : H → Paired.Status} (S : H → Finset X) (M : H → ℚ),
    (∀ j, Paired.History p key (fromRoute v) (S j) b (M j) (g j)) →
    (∀ j, Paired.ChainHistory.ordinary (g j)) → (∀ j, (S j).Nonempty) →
    ∀ i, i ≤ 65 → billRow u b (fromRoute v) g G i ≤ F (fun j => kind b (g j)) i

variable {U : (H → X) → Terms}
theorem propagate (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u)
    (b : Fin 11) {F G : Table H} (nz : ∀ s j, 0 ≤ G s j) (nf : ∀ s j, 0 ≤ F s j)
    (ok : Step p key v b.val F G) (later : Good p key v U (b.val+1) G) :
    Good p key v U b.val F := by
  intro g S M old og i hi
  have q (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  have q' := prod_nonneg (s:=univ) (fun j _ => q j)
  by_cases ne : ∀ j, (S j).Nonempty
  swap
  · have e : Fintype.piFinset S = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun a ha => ne fun j => ⟨a j,Fintype.mem_piFinset.mp ha j⟩
    rw [e,sum_empty]
    exact mul_nonneg q' (nf _ _)
  have h := jointBound hu hw (fun _ a _ => hp a) b.isLt old og q
    (bill p v U b i) (fun a z => debitPos _ _ _ _ _ (U a).hm (U a).hd (U a).hx)
    (fun r z => row b.val (fun j => (r j).run) z i
        (G (fun j => stepKind (kind b.val (g j)) (r j))))
    (fun _ _ => rowPos _ _ _ _ (nz _)) (by
      intro r T N sub ne' matchR og' hist z
      apply fiber
      · exact fun a ha j => (matchR j (a j) (Fintype.mem_piFinset.mp ha j)).1
      have flow : (fun j => kind (b.val+1) ((g j).after b.val (r j) true)) =
          (fun j => stepKind (kind b.val (g j)) (r j)) := by
        funext j
        obtain ⟨x,hx⟩ := ne' j
        exact kindUpdate (old j) (sub j hx) (matchR j x hx)
      rw [←flow]
      exact later T N hist og')
  have ev (a : H → X) : value p v U a b.val i =
      (∑ z, bill p v U b i a z) / (radix b.val:ℚ)^Fintype.card H := stripSplit b _
  simp_rw [ev]
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right h (by positivity : (0:ℚ) ≤ (radix b.val:ℚ)^Fintype.card H)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ok S M old og ne i hi) q'

theorem allBlocks (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u)
    {F : ℕ → Table H} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (ok : ∀ b < 11, Step p key v b (F b) (F (b+1))) (last : Good p key v U 11 (F 11))
    (b : ℕ) (hb : b ≤ 11) : Good p key v U b (F b) := by
  induction hb using Nat.decreasingInduction with
  | self => exact last
  | of_succ i h ih =>
    exact propagate hu hw hp ⟨i,h⟩ (nz _ h) (nz _ (by omega)) (ok i h) ih
#print axioms allBlocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
