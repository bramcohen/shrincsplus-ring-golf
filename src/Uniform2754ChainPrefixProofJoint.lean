import Uniform2754ChainPrefixProofSwitch
import Uniform2754ChainPrefixProofForward
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u : ℕ} {b : Fin 11}

abbrev Cuts := ℕ → Bool → Bool → Window → ℕ

def Detailed (u n : ℕ) (b : Fin 11) (Q : ℕ → Scalar) (P : ℕ → Price) (C : Cuts) :=
  ∀ a, a < b.val → ∀ i j (w : Window), w.k+w.x+w.y+w.z ≤ n →
    let r := w.x+w.y+w.z
    let c := C a i j w
    schedule (Fine.grid n u a w) (stopAt c (localPrice u a n w i j (Q (a+1)))) 0 0 +
    schedule (grid n u a w.k r) (fromCut c (price u a n w.k r i j (P (a+1)))) 0 0 ≤ Q a i j w

def Pooled (u n : ℕ) (b : Fin 11) (P : ℕ → Price) :=
  ∀ a, a < b.val → ∀ i j k r, k+r ≤ n →
    schedule (grid n u a k r) (price u a n k r i j (P (a+1))) 0 0 ≤ P a i j k r

theorem propagate (hu : Width u) (P : ℕ → Price) (rows : Pooled u n b P)
    (L : Local (Fin n)) (last : Controls n b.val L (P b.val))
    (t : ℕ) (ht : t ≤ b.val) :
    Controls n (b.val-t) (run u b L t) (P (b.val-t)) := by
  induction t with
  | zero => exact last
  | succ t ih =>
    intro i j g w r h lo hi
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have sz := h.size
    rw [Fintype.card_fin] at sz
    have next : Controls n (a+1) (run u b L t) (P (a+1)) := by
      rw [show a+1=b.val-t by unfold a;omega]
      exact ih (by omega)
    rw [run]
    change avg (fun f => linear u a f best (run u b L t) i j g) ≤ P a i j w.k r
    rw [Mixed.wholeMean]
    refine le_trans ?_ ((envelope hu (ha.trans b.isLt) h r lo hi
      (price u a n w.k r i j (P (a+1))) (fun _ _ => le_max_left ..) 0 0).trans
      (rows a ha i j w.k r (by omega)))
    rw [←objective]
    apply sum_le_sum
    intro p _
    by_cases e : weight g u a p = 0
    · change weight g u a p * _ ≤ weight g u a p * _
      rw [e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (cheap i j h r lo next p e)
      (prod_nonneg fun _ _ => rateNonneg ..)

theorem chain (hu : Width u) (Q : ℕ → Scalar) (P : ℕ → Price) (C : Cuts)
    (rows : Detailed u n b Q P C) (pool : Pooled u n b P)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w)
    (endCap : Controls n b.val L (P b.val))
    (t : ℕ) (ht : t ≤ b.val) (i j : Bool) (g : Fin n → Status) (w : Window)
    (h : Tracks (b.val-t) g w) : run u b L t i j g ≤ Q (b.val-t) i j w := by
  induction t generalizing i j g w with
  | zero => exact last i j g w h
  | succ t ih =>
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have sz := h.size
    rw [Fintype.card_fin] at sz
    have next : Controls n (a+1) (run u b L t) (P (a+1)) := by
      rw [show a+1=b.val-t by unfold a;omega]
      exact propagate hu P pool L endCap t (by omega)
    rw [run]
    refine le_trans ?_ (rows a ha i j w sz)
    refine switched hu (ha.trans b.isLt) h _ le_rfl (by omega) _ i j _ _ _
      (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..) ?_ ?_
    · intro p e _
      refine detail i j h ?_ p e
      rw [show b.val-(t+1)+1=b.val-t by omega]
      exact ih (by omega)
    · intro p e _
      exact cheap i j h _ le_rfl next p e

#print axioms chain
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
