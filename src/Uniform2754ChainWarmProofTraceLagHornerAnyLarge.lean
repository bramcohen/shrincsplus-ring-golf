import Uniform2754ChainWarmProofTraceLagHornerAnySmall
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

namespace AnyLoad
namespace Large

/-- Keep singleton and pair masks exact in short rows. Long rows use the class
    ceiling as the original fee. The input count stays available everywhere. -/
structure Rates where
  q : ℕ
  early : Bool → ℕ → ℕ → ℕ → ℕ → ℕ
  late : Bool → ℕ × ℕ → ℕ → ℕ → ℕ → ℕ

namespace Rates
variable (M : Rates)

def earlySlot (big : Bool) (m : Mask) :=
  if 13 ≤ M.q ∧ big then m.card
  else if m.card = 3 then (if 0 ∈ m then 7 else 14)
  else (maskSlot m).val

def lateSlot (big : Bool) (v : Mask) (n s : ℕ) :=
  if 13 ≤ M.q ∧ (big ∨ 4 ≤ s) then lastKey (n%12,v) else (n,(maskSlot v).val)

def front (d : Fin 4) (m : Mask) :=
  ∀ big k a h,k+a ≤ M.q → h ≤ a →
    initialRows M.q d k m big a 0 h ≤ M.early big (M.earlySlot big m) k a h

def back (n : ℕ) (v : Mask) :=
  ∀ big s e j,e ≤ M.q → s ≤ e → j ≤ e →
    finalRows M.q n v big e s j ≤ M.late big (M.lateSlot big v n s) s e j

def valid :=
  (∀ d,∀ m ∈ Bands.first d,M.front d m) ∧
  (∀ n v,PhysicalSum.ChainRim.PackedRow.MenuDP.allowed M.q (n,v) → M.back n v)

theorem earlyLe (g : M.valid) {d : Fin 4} {k a h : ℕ} {m : Mask} (big : Bool)
    (hm : m ∈ Bands.first d) (hk : k+a ≤ M.q) (hh : h ≤ a) :
    frontRow M.q d k m big a h ≤ M.early big (M.earlySlot big m) k a h := by
  by_cases hi : 13 ≤ M.q ∧ big
  · simp only [frontRow,if_pos hi,ceilingOn]
    apply Finset.sup_le
    rintro ⟨d',m'⟩ hx
    obtain ⟨_,hm',he⟩ := mem_filter.mp hx
    have eq : M.earlySlot big m' = M.earlySlot big m := by
      simpa only [earlySlot,if_pos hi] using (show m'.card = m.card from he)
    rw [←eq]
    exact g.1 d' m' hm' big k a h hk hh
  simpa only [frontRow,if_neg hi] using g.1 d m hm big k a h hk hh

theorem lateLe (g : M.valid) {n s e j : ℕ} (v : Mask) (big : Bool)
    (hn : PhysicalSum.ChainRim.PackedRow.MenuDP.allowed M.q (n,v)) (he : e ≤ M.q) (hs : s ≤ e) (hj : j ≤ e) :
    backRow M.q n v big s e j ≤ M.late big (M.lateSlot big v n s) s e j := by
  by_cases hi : 13 ≤ M.q ∧ (big ∨ 4 ≤ s)
  · simp only [backRow,if_pos hi,ceilingOn]
    apply Finset.sup_le
    rintro ⟨n',v'⟩ hx
    obtain ⟨_,hn',hk⟩ := mem_filter.mp hx
    have eq : M.lateSlot big v' n'.val s = M.lateSlot big v n s := by
      simp only [lateSlot,if_pos hi,Nat.mod_eq_of_lt n'.isLt]
      exact hk
    rw [←eq]
    exact g.2 n'.val v' hn' big s e j he hs hj
  simpa only [backRow,if_neg hi] using g.2 n v hn big s e j he hs hj

theorem admissible (v : Mask) (n : ℕ) (hn : n ≤ M.q) :
    PhysicalSum.ChainRim.PackedRow.MenuDP.allowed M.q (lateClass v (Send.Sleep.capAt M.q n),v) := by
  have hc : Send.Sleep.capAt M.q n ≤ M.q := by unfold Send.Sleep.capAt; split <;> omega
  by_cases h : PhysicalSum.ChainRim.PackedRow.isolated v
  · simp only [PhysicalSum.ChainRim.PackedRow.MenuDP.allowed,lateClass,if_pos h]
    exact ⟨by omega,fun he => (he h).elim⟩
  simp [PhysicalSum.ChainRim.PackedRow.MenuDP.allowed,lateClass,h]

def ceiling (k n : ℕ) (m v : Mask) (s p y : ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ r ∈ range (M.q+1),sparseCell M.q p y s r b
      (M.early b.high (M.earlySlot b.high m) k)
      (M.late b.high (M.lateSlot b.high v n s) s)

theorem ceilingLe (g : M.valid) {d : Fin 4} {k l p y s : ℕ} {m v : Mask}
    (hm : m ∈ Bands.first d) (hk : k+p ≤ M.q) (hs : s ≤ k)
    (hn : PhysicalSum.ChainRim.PackedRow.MenuDP.allowed M.q (lateClass v l,v)) :
    menuNat M.q d ((k,l,m,v),s,p,y) ≤ M.ceiling k (lateClass v l) m v s p y := by
  simp only [menuNat,ceiling]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro r _
  apply raisedCell
  · intro a ha h hh
    exact M.earlyLe g (k:=k) (a:=a) (h:=h) b.high hm (by omega) hh
  intro e he hse j hj
  exact M.lateLe g (e:=e) (s:=s) (j:=j) v b.high hn (by omega) hse hj

def contains (F : Fee) :=
  ∀ (m v : Fin 16),m.val ≠ 0 → ∀ k j b s p y : ℕ,
    j+s ≤ k → b < 26 → k+b ≤ M.q → k+p ≤ M.q → y ≤ s+p →
      M.ceiling k (lateClass (masked v) (Send.Sleep.capAt M.q (j+b))) (masked m) (masked v) s p y *
        p.factorial * 2048^(M.q-(s+p)) ≤ F m.val v.val k j b s p y

theorem permit (g : M.valid) (d : Fin 4) (F : Fee) (h : M.contains F) : authorized M.q d F := by
  rintro k hk m hm v ⟨s,p,y⟩ hx j hj b hb hl
  simp only [compactList,mem_filter,mem_product,mem_range] at hx
  dsimp only at hj
  have hne : (maskSlot m).val ≠ 0 := by
    have hm' := EightMenu.ownedSlot d m hm
    exact Nat.ne_of_gt (mem_filter.mp hm').2.1
  have he := h (maskSlot m) (maskSlot v) hne k j b s p y hj hb hl (by omega) (by omega)
  simp only [maskSlot_ok] at he
  have hmcap := M.ceilingLe g (l:=Send.Sleep.capAt M.q (j+b)) (k:=k) (v:=v) (p:=p)
    (s:=s) (y:=y) hm (by omega) (by omega) (M.admissible v (j+b) (by omega))
  simp only [panelFee,panelMask]
  exact le_trans (Nat.mul_le_mul_right (2048^(M.q-(s+p)))
    (Nat.mul_le_mul_right p.factorial hmcap)) he

#print axioms permit
