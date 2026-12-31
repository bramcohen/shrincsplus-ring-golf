import Uniform2752TerminalRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 950000

abbrev MenuKey (q : ℕ) :=
  Fin (q+1) × Fin (q+1) × Fin (q+1) × Fin 4 × Fin 4

def menuValue (u b q : ℕ) (F : CountFee) (h : Bool) (k : ℕ)
    (a : MenuKey q) : ℕ :=
  let (x,y,z,ty,tz) := a
  if k+x.val+y.val+z.val ≤ q ∧ (y.val=0 → ty.val=0) ∧ (z.val=0 → tz.val=0) then
    ∑ t ∈ exits q, rateRow u b q h ⟨k,x,y,z,0,ty,tz⟩ t * F t.1 t.2
  else 0

def menuApply (u b q : ℕ) (F : CountFee) : CountFee :=
  fun h k => univ.sup (menuValue u b q F h k)

theorem menu_iff (u b q : ℕ) (F G : CountFee) :
    TaggedCount u b q F G ↔ ∀ h k, menuApply u b q F h k ≤ G h k := by
  constructor
  · intro ok h k
    refine Finset.sup_le ?_
    rintro ⟨x,y,z,ty,tz⟩ _
    simp only [menuValue]
    split
    · next guard =>
      rw [← countRun_rateRow]
      exact ok ⟨k, by omega⟩ x y z guard.1 ty tz h guard.2.1 guard.2.2
    · exact Nat.zero_le _
  · intro ok k x y z hk ty tz h hy hz
    have bound := (Finset.le_sup (f := menuValue u b q F h k.val)
      (mem_univ ((x,y,z,ty,tz) : MenuKey q))).trans (ok h k)
    rw [countRun_rateRow]
    simpa only [menuValue, hk, hy, hz, and_self, ↓reduceIte] using bound

def MenuLe (F G : CountFee) : Prop := ∀ h k, F h k ≤ G h k

def MenuChain (u q : ℕ) (bs : List ℕ) (V : ℕ → CountFee) : Prop :=
  ∀ m, m < bs.length → TaggedCount u (bs.getD m 0) q (V m) (V (m+1))

theorem menu_mono_left {u b q : ℕ} {F F' G : CountFee}
    (le : MenuLe F F') (s : TaggedCount u b q F' G) :
    TaggedCount u b q F G := by
  intro k x y z fit ty tz h ey ez
  refine le_trans ?_ (s k x y z fit ty tz h ey ez)
  rw [countRun_rateRow, countRun_rateRow]
  exact sum_le_sum fun t _ => Nat.mul_le_mul_left _ (le t.1 t.2)

#print axioms menu_mono_left

def menuProduct (u q : ℕ) : List ℕ → CountFee → CountFee
  | [], F => F
  | b :: bs, F => menuProduct u q bs (menuApply u b q F)

theorem menu_chain_le (u q : ℕ) (bs : List ℕ) (V : ℕ → CountFee)
    (ch : MenuChain u q bs V) (F : CountFee) (hf : MenuLe F (V 0)) :
    MenuLe (menuProduct u q bs F) (V bs.length) := by
  induction bs generalizing V F with
  | nil => exact hf
  | cons b bs ih =>
    have head : TaggedCount u b q (V 0) (V 1) := ch 0 (by simp)
    have tail : MenuChain u q bs (fun m => V (m+1)) := by
      intro m hm
      simpa [List.getD] using ch (m+1) (by simpa using hm)
    exact ih (fun m => V (m+1)) tail (menuApply u b q F)
      ((menu_iff u b q F (V 1)).mp (menu_mono_left hf head))

theorem menu_chain (u q : ℕ) (bs : List ℕ) (V : ℕ → CountFee)
    (ch : MenuChain u q bs V) :
    MenuLe (menuProduct u q bs (V 0)) (V bs.length) :=
  menu_chain_le u q bs V ch (V 0) (fun _ _ => le_rfl)

theorem menu_reach {u q : ℕ} {bs : List ℕ} {F G : CountFee}
    (r : ∃ V : ℕ → CountFee, V 0 = F ∧ V bs.length = G ∧ MenuChain u q bs V) : MenuLe (menuProduct u q bs F) G := by
  obtain ⟨V, rfl, rfl, ch⟩ := r
  exact menu_chain u q bs V ch

#print axioms menu_iff
#print axioms menu_chain_le
#print axioms menu_chain
#print axioms menu_reach
end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
