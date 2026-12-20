import Uniform2754HighSourceOrderedEventOrdPremiumMask
import Uniform2754HighSourceOrderedEventOrdVisitLeaf

/-! Read the open siblings from a bucket, then bound the probability
of an exact readout by the joint visit recursion at any block start. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] {q : ℕ}
    (k : Fin 3) (p : Contacts.Path) (day : D → ℕ)

def openMask (b : Bucket q) : Finset D :=
  univ.filter fun d => OpenJ k b (46 - (day d + 1)) (day d + 1) (Sibling p (day d))

def maskRoots (S : Finset D) (t : ℕ) : Finset Site :=
  (S.filter fun d => day d + 1 = t).image fun d => Sibling p (day d)

omit [Fintype D] in
theorem mask_desc (a : ℕ) (ha : ∀ d, a ≤ day d) (S : Finset D) :
    ∀ t, a ≤ t → ∀ x ∈ maskRoots p day S t, DescZ (p.site a) (t-a) x := by
  intro t _ x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  rw [← (mem_filter.mp hd).2, show day d + 1 - a = day d - a + 1 by have := ha d; omega]
  apply descZ_step
  simpa [pathTapes, Nat.add_sub_of_le (ha d)] using descZ_pos (pathTapes p) () a (day d-a)

theorem mask_future (a : ℕ) (b : Bucket q) (S : Finset D)
    (he : openMask k p day b = S) : FutV k (maskRoots p day S) b a := by
  intro t _ _ x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,ht⟩ := mem_filter.mp hd
  rw [← he] at hs
  rw [← ht]
  exact (mem_filter.mp hs).2

theorem mask_cut (a T : ℕ) (ha : ∀ d, a ≤ day d)
    (hat : a ≤ T) (ht : T ≤ 46) (hcut : T ≤ a + 10)
    (H : Fin q → Ticket → Prop) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hin : ∀ t (i : Fin q) (v : Site), a ≤ t → t ≤ a + 9 →
      (∃ x, DescZ (p.site a) (t - a) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t)
    (S : Finset D) (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (BlockCls k (p.site a) a H T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ maskRoots p day S T, OpenJ k b (46 - T) T x) ∧
        FutV k (maskRoots p day S) b (T + 1)) (fun _ => W Y)) :
    jointMass (history H) (openMask k p day) S ≤
      probability (history H) * VrecVT q r (maskRoots p day S) W (T-a) a ∅ := by
  have h := setrecV_block k (p.site a) a H _ (mask_desc p day a ha S) r hr hin T ht hcut
    W hW hbase (T-a) a ∅ (by omega) H
    (blockCls_start k (p.site a) a H a le_rfl ∅ (by simp))
  simp only [empty_union] at h
  apply le_trans _ h
  apply probMono
  intro b hb
  exact ⟨hb.1, (FutV_succ k _ b a (by omega)).mp (mask_future k p day a b S hb.2)⟩

#print axioms mask_cut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
