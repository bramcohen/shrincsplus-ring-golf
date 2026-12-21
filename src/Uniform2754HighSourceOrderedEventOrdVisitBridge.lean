import Uniform2754HighSourceOrderedEventOrdRootShared
import Uniform2754HighSourceOrderedEventOrdWordPrice
import Uniform2754HighSourceOrderedEventOrdVisitDiff

/-! First cut for sibling roots. The input W prices the remaining open nodes and future roots. A numerical application still needs to bound the correction and to establish the frontier estimate for the chosen W. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
open ForestMass ForestCert.WordDP
variable (large wide z : Bool)
local notation "P" => parameters large wide z
local notation "q" => Forest.FPar.q P
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)

private theorem first_block_of_core (k : Fin 3) (p : Contacts.Path)
    (roots : ℕ → Finset Site)
    (hs : ∀ t, roots t ⊆ fullRoots p.site p.dir t)
    (hc : GC (q : ℚ) r F roots (rowA P) (rowB P) 46 0 ∅ ≤ 13/10)
    (H : Fin q → Ticket → Prop)
    (hin : ∀ t (i : Fin q) (v : Site), 0 ≤ t → t ≤ 0 + 9 →
      (∃ x, DescZ (p.site 0) (t - 0) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t)
    (T : ℕ) (ht : T ≤ 10)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (BlockCls k (p.site 0) 0 H T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => W Y)) :
    probability (fun b : Bucket q => history H b ∧ FutV k roots b 0) ≤
      probability (history H) * (PP F roots 0 * (13/10) + correction q r roots W T 0 ∅) := by
  have hr : ∀ t, 0 ≤ t → ∀ x ∈ roots t, DescZ (p.site 0) (t - 0) x := by
    intro t _ x hx
    have hm := hs t hx
    unfold fullRoots at hm
    split at hm
    · rename_i ht'
      obtain _|s := t
      · omega
      rw [mem_singleton] at hm
      subst x
      have hv : DescZ (p.site 0) s (p.site s) := by
        simpa [pathTapes] using descZ_pos (pathTapes p) () 0 s
      exact descZ_step hv _
    · simp at hm
  have h := setrecV_block k (p.site 0) 0 H roots hr r (rowR_nonneg _ _) hin T (by omega) ht
    W hW hbase T 0 ∅ (by omega) H (blockCls_start k (p.site 0) 0 H 0 le_rfl ∅ (by simp))
  rw [price_split _ _ _ _ T 0 ∅ (by omega)] at h
  simp only [empty_union] at h
  simp only [FutV_succ k roots _ 0 (by decide)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (price_of_core large wide z roots hc) _) (probNN _))

theorem first_block (target : SharedTarget) (k : Fin 3) (p : Contacts.Path)
    (roots : ℕ → Finset Site) (hs : ∀ t, roots t ⊆ fullRoots p.site p.dir t)
    (H : Fin q → Ticket → Prop)
    (hin : ∀ t (i : Fin q) (v : Site), 0 ≤ t → t ≤ 0 + 9 →
      (∃ x, DescZ (p.site 0) (t - 0) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t)
    (T : ℕ) (ht : T ≤ 10)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (BlockCls k (p.site 0) 0 H T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => W Y)) :
    probability (fun b : Bucket q => history H b ∧ FutV k roots b 0) ≤
      probability (history H) * (PP F roots 0 * (13/10) + correction q r roots W T 0 ∅) := by
  exact first_block_of_core large wide z k p roots hs
    (core_of_shared large wide z p.dir p.site p.follows hs (le_refl 46) target)
    H hin T ht W hW hbase

theorem first_block_root (target : RootSharedTarget) (k : Fin 3) (p : Contacts.Path)
    (roots : ℕ → Finset Site) (hs : ∀ t, roots t ⊆ fullRoots p.site p.dir t)
    (H : Fin q → Ticket → Prop)
    (hin : ∀ t (i : Fin q) (v : Site), 0 ≤ t → t ≤ 0 + 9 →
      (∃ x, DescZ (p.site 0) (t - 0) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t)
    (T : ℕ) (ht : T ≤ 10)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (BlockCls k (p.site 0) 0 H T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => W Y)) :
    probability (fun b : Bucket q => history H b ∧ FutV k roots b 0) ≤
      probability (history H) * (PP F roots 0 * (13/10) + correction q r roots W T 0 ∅) := by
  exact first_block_of_core large wide z k p roots hs
    (core_of_root_shared large wide z p.dir p.site p.follows target hs (le_refl 46))
    H hin T ht W hW hbase

#print axioms first_block_root
#print axioms first_block

/-- Fresh helpers satisfy the incoming condition on the wide row.
The constant frontier illustrates consistency, with no tightness claim. -/
theorem fresh_inputs (wide : Bool) (p : Contacts.Path)
    (roots : ℕ → Finset Site) (T : ℕ) :
    let k : Fin 3 := if wide then 2 else 0
    let H : Fin 29 → Ticket → Prop := fun _ _ => True
    let rate := rowR (if wide then 64 else 16) false
    probability (history H) = 1 ∧
    (∀ t (i : Fin 29) (v : Site), 0 ≤ t → t ≤ 0 + 9 →
      (∃ x, DescZ (p.site 0) (t - 0) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * rate t) ∧
    (∀ Y, BoxIH (BlockCls k (p.site 0) 0 H T Y) (fun b : Bucket 29 =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => 1)) := by
  intro k H rate
  refine ⟨?_,?_,?_⟩
  · rw [historyProb]
    exact prod_eq_one fun _ _ => prob_true (default : Ticket)
  · intro t i v _ ht _
    have he : rate t = rateWide k t := by
      unfold rate k
      cases wide <;> rfl
    rw [he]
    exact fresh k t (by omega) v
  · intro Y J _
    rw [mul_one]
    exact probMono fun _ h => h.1

#print axioms fresh_inputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
