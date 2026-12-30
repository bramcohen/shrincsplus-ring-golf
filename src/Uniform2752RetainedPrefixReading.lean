import Uniform2752RetainedPrefixRun
import Uniform2752LargeFirstReadArrival

/-! Physical transitions for the three ways of naming a run. A block
entry continues the existing center. An additional arrival needs a
position and an entry bit. A compulsory arrival at a near marker
already has its position and pays just the bit and continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor FirstCover.Rank
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {u : ℕ} (hw : u ≤ 2049) (w : Path) {s i d : ℕ} {E : Finset (Tape45 u)}

def stop (s d : ℕ) := s + min 4 (d+1)

theorem entry_visit (time : s+4 ≤ 45)
    (reads : ∀ y ∈ E, Reading (walk45 hw y) w s 0 d) :
    Visit hw E s (stop s d) (w.site s).val (releaseSite w s d).val := by
  refine ⟨Nat.le_add_right _ _,by unfold stop; omega,?_,?_,?_⟩
  · intro y hy
    exact congrArg Fin.val (reads y hy).start
  · intro y hy v hv
    exact (reads y hy).directions (reads v hv)
  intro y hy
  exact congrArg Fin.val (reads y hy).release

theorem arrival_visit (time : s+4 ≤ 45) (le : i+1 ≤ d) (hd : d ≤ 4)
    (reads : ∀ y ∈ E, Incoming (walk45 hw y) w s i d) :
    Visit hw E (s+i) (stop s d) (arrivalSite w (s+i)) (releaseSite w s d).val := by
  refine ⟨by unfold stop; omega,by unfold stop; omega,?_,?_,?_⟩
  · exact fun y hy => (reads y hy).start.1
  · exact fun y hy v hv => (reads y hy).directions (reads v hv)
  exact fun y hy => congrArg Fin.val (reads y hy).run.release

theorem entry_bits (s d : ℕ) :
    stop s d - s = (readSet 0 d).card := by
  rw [read_card]
  unfold stop
  omega

theorem arrival_bits (s : ℕ) (le : i+1 ≤ d) (hd : d ≤ 4) :
    stop s d - (s+i) = (readSet (i+1) d).card + 1 := by
  rw [read_card]
  unfold stop
  omega

variable {L : Type} (o : Fin u) (B : Finset L)
    {D : Finset (Tape45 u)} {M : ℚ} {l : L}

theorem pay_entry (sub : E ⊆ D) (time : s+4 ≤ 45)
    (reads : ∀ y ∈ E, Reading (walk45 hw y) w s 0 d)
    (old : tapeBound hw o B l (.released s (w.site s).val) D M) :
    tapeBound hw o B l (.released (stop s d) (releaseSite w s d).val) E
      (M * (1 / 2^(readSet 0 d).card)) := by
  rw [← entry_bits s]
  exact extend_run hw o B sub (entry_visit hw w time reads) old

theorem pay_extra {last : Last} (sub : E ⊆ D) (time : s+4 ≤ 45)
    (le : i+1 ≤ d) (hd : d ≤ 4)
    (reads : ∀ y ∈ E, Incoming (walk45 hw y) w s i d)
    (prev : earlier (s+i) last) (old : tapeBound hw o B l last D M) :
    tapeBound hw o B l (.released (stop s d) (releaseSite w s d).val) E
      (M * (numerator u o.val (s+i) (arrivalSite w (s+i)) last / 4096 /
        2^(readSet (i+1) d).card)) := by
  have h := next_position hw o B sub (arrival_visit hw w time le hd reads) prev old
  rw [arrival_bits s le hd,pow_succ,mul_comm ((2:ℚ)^_),div_mul_eq_div_div,
    ← div_mul_eq_div_div _ 2048 2] at h
  norm_num at h
  exact h

theorem pay_forced (sub : E ⊆ D) (time : s+4 ≤ 45)
    (le : i+1 ≤ d) (hd : d ≤ 4)
    (reads : ∀ y ∈ E, Incoming (walk45 hw y) w s i d)
    (old : tapeBound hw o B l (.released (s+i) (arrivalSite w (s+i))) D M) :
    tapeBound hw o B l (.released (stop s d) (releaseSite w s d).val) E
      (M * ((1/2) / 2^(readSet (i+1) d).card)) := by
  have h := extend_run hw o B sub (arrival_visit hw w time le hd reads) old
  rw [arrival_bits s le hd,pow_succ,mul_comm ((2:ℚ)^_),div_mul_eq_div_div] at h
  exact h

#print axioms pay_entry
#print axioms pay_extra
#print axioms pay_forced
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
