import Uniform2754LightDotWindows

/-! UNTESTED. Each menu field decodes its own three tags and flag.
Only occupancy counts remain to be enumerated. Empty fields cost zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000

namespace FitMenu

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak f n) (f n)

theorem peak_le (f : ℕ → ℕ) (n a : ℕ) : peak f n ≤ a ↔ ∀ i < n, f i ≤ a := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak, max_le_iff, ih]
    constructor
    · rintro ⟨prev, last⟩ i hi
      by_cases h : i = n
      · subst i; exact last
      · exact prev i (by omega)
    · exact fun all => ⟨fun i hi => all i (by omega), all n (by omega)⟩

def tag (w : Window) := 4 + 16*w.tx + 4*w.ty + w.tz

def field (f : Bool → Window → ℕ) (q g j : ℕ) :=
  let h := decide (3 ≤ g)
  let t := j-4
  peak (fun k => if groupOf h k = g then
    peak (fun x => peak (fun y => peak (fun z =>
      let w : Window := ⟨k,x,y,z,t/16,t/4%4,t%4⟩
      if windowOk q w && decide (tag w = j) then f h w else 0)
      (q-k-x-y+1)) (q-k-x+1)) (q-k+1) else 0) (q+1)

theorem field_le (f : Bool → Window → ℕ) (q g j a : ℕ) :
    field f q g j ≤ a ↔
      ∀ h w, domain q w → groupOf h w.k = g → tag w = j → f h w ≤ a := by
  constructor
  · intro bd h w hw hg hj
    subst g
    subst j
    have flag : decide (3 ≤ groupOf h w.k) = h := by
      cases h <;> simp [groupOf] <;> omega
    have size : w.k+w.x+w.y+w.z ≤ q := hw.1
    obtain ⟨_, hx, hy, hz, ax, ay, az⟩ := hw
    have live : windowOk q w = true := by
      simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨size, hx⟩, hy⟩, hz⟩, ax⟩, ay⟩, az⟩
    have same : (⟨w.k,w.x,w.y,w.z,(tag w-4)/16,(tag w-4)/4%4,(tag w-4)%4⟩ : Window) = w := by
      have x : (tag w-4)/16 = w.tx := by unfold tag; omega
      have y : (tag w-4)/4%4 = w.ty := by unfold tag; omega
      have z : (tag w-4)%4 = w.tz := by unfold tag; omega
      rw [x, y, z]
    simp only [field, flag, peak_le] at bd
    have row := bd w.k (by omega)
    rw [if_pos rfl] at row
    simp only [peak_le] at row
    have pay := row w.x (by omega) w.y (by omega) w.z (by omega)
    simpa [same, live] using pay
  · intro bd
    simp only [field, peak_le]
    intro k hk
    split
    · rename_i hg
      simp only [peak_le]
      intro x hx y hy z hz
      split
      · rename_i ok
        simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨⟨⟨⟨size, tx⟩, ty⟩, tz⟩, ax⟩, ay⟩, az⟩, hj⟩ := ok
        exact bd _ ⟨k,x,y,z,(j-4)/16,(j-4)/4%4,(j-4)%4⟩
          ⟨size, tx, ty, tz, ax, ay, az⟩ hg hj
      · exact Nat.zero_le _
    · exact Nat.zero_le _

#print axioms field_le
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
