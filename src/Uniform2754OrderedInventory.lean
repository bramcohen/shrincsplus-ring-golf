import Uniform2754ChainOrderedProofNativeDominates
import Uniform2754OrderedTallyGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Cell
abbrev Key := (ℕ × ℕ) × (Fin 4 → ℕ)

def sizes (n : ℕ) (v : Window) (d : Key) : ℕ → ℕ
  | 0 => v.x
  | 1 => v.y
  | 2 => d.1.1
  | 3 => d.1.2
  | 4 => n-v.x-v.y-d.1.1-d.1.2-v.k
  | _ => v.k

def tiers (d : Key) (a : ℕ) := if ha : a < 4 then d.2 ⟨a,ha⟩ else 1

def keys (n : ℕ) (w v : Window) : Finset Key :=
  (((range (v.z+1) ×ˢ range (w.z+1)) ×ˢ
    Fintype.piFinset (fun _ : Fin 4 => ({1,2,4} : Finset ℕ)))).filter fun d =>
      v.x+v.y+d.1.1+d.1.2+v.k ≤ n ∧ ∀ a : Fin 4, d.2 a = 1 ∨
        (0 < sizes n v d a.val ∧ d.2 a ≤ limit w v a.val)

theorem encode {n : ℕ} {w v : Window} {s t : ℕ → ℕ}
    (ok : Allowed w v n s t) :
    ∃ d ∈ keys n w v, hist false s t = hist false (sizes n v d) (tiers d) := by
  let d : Key := ((s 2,s 3), fun a => t a.val)
  have tot := ok.total
  simp only [sum_range_succ,sum_range_zero,zero_add] at tot
  have eq : ∀ a ∈ range 6, sizes n v d a = s a := by
    intro a ha
    have z := mem_range.mp ha
    have x := ok.x
    have y := ok.y
    have k := ok.center
    interval_cases a <;> simp [sizes,d] <;> omega
  have b (a : Fin 4) := ok.badges a.val (mem_range.mpr (by omega))
  refine ⟨d,mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ok.z),mem_range.mpr (Nat.lt_succ_of_le ok.old)⟩,
    Fintype.mem_piFinset.mpr ?_⟩,?_,?_⟩,?_⟩
  · intro a
    simp only [d,mem_insert,mem_singleton]
    have := b a
    tauto
  · simp only [d,←ok.x,←ok.y,←ok.center]
    omega
  · intro a
    rw [eq _ (mem_range.mpr (by omega))]
    exact (b a).imp_right fun q => ⟨q.2.1,q.2.2.2⟩
  unfold hist
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [eq a ha,tiers]
  split
  · rfl
  have := ok.badges a ha
  rw [show t a = 1 by omega]

theorem inventory {n : ℕ} {w v : Window} {y : Fin n → Census.Group} (h : Counts w v y) :
    ∃ d ∈ keys n w v, univ.val.map y = hist false (sizes n v d) (tiers d) := by
  obtain ⟨s,t,ok,e⟩ := histogram h false
  obtain ⟨d,hd,f⟩ := encode ok
  refine ⟨d,hd,?_⟩
  simpa [Function.comp_def,retag] using e.trans f

#print axioms inventory
end Cell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
