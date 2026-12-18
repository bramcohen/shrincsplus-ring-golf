import Alias29ContactsPairKron
import Alias29ContactsPairTerminal
import Alias29ContactsPairCertificate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800

structure Numeric (u q : ℕ) (F : ℕ → Scalar) (A : Schedule) : Prop where
  pos : ∀ b, b<11 → ∀ i j w, validState w q → ∀ a l, 0 ≤ A b i j w a l
  terminal : ∀ i j w, validState w q → Paired.terminal q i j w ≤ F 11 i j w
  kernel : ∀ b, b<11 → ∀ i j w, validState w q → ∀ n : Bool → ℕ, w.k+w.x+n false+n true ≤ q →
    avg (stripped u b q w i j n (F (b+1))) ≤ A b i j w (n false) (n true)
  arithmetic : ∀ b, b<11 → ∀ i j w, validState w q →
    row q (capBase w u b q) (capCode w u b q) (den u b) (A b i j w) ≤ F b i j w

variable {u q b : ℕ} {F : ℕ → Scalar} {A : Schedule} {g : Fin q → Status}
  {w : Window} {p : Pick (Fin q)}

theorem maxLoad (r : Fits b g w) (h : weight g u b p ≠ 0) :
    w.k + w.x + load p false + load p true ≤ q := by
  have z : (atAge b g 0).card + (atAge b g 1).card + load p false + load p true ≤
      (univ : Finset (Fin q)).card := by
    simp only [atAge,load,card_eq_sum_ones,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases l : ageAt b (g j)=0
    · simp [l,validOff h _ ((legalAge (r.reach.1 j)).1.mp l)]
    by_cases t : ageAt b (g j)=1
    · have y : p j=none := by
        cases e : p j
        · rfl
        apply False.elim;apply h
        apply prod_eq_zero (mem_univ j)
        rw [e]
        cases m : g j with
        | centered | pending => simp [m,ageAt] at t
        | released a i rad mark =>
          rw [m] at t
          change min 4 (b-a)=1 at t
          simp [Status.live,sideRate,Status.rate,enter,show b-a≤1 by omega]
      simp [y,t]
    cases e : p j with
    | none => simp [l,t]
    | some x => cases x <;> simp [l,t]
  rw [card_univ,Fintype.card_fin,r.k] at z
  have := r.x
  omega

theorem validFits (t : Fits b g w) : validState w q :=
  ⟨t.capX,t.capY,t.capZ,by simpa only [Fintype.card_fin] using t.size⟩

theorem Numeric.certificate (h : Numeric u q F A) : Certificate u q F A := by
  refine ⟨h.pos,?_,?_,h.arithmetic⟩
  · intro i j g w t
    have s := terminalBound t i j
    rw [Fintype.card_fin] at s
    exact s.trans (h.terminal i j w (validFits t))
  intro b hb i j g w t p hp
  simp_rw [strippedEq hp t,Fintype.card_fin]
  exact h.kernel b hb i j w (validFits t) (load p) (maxLoad t hp)

theorem numericBill (k : Fin 3) (seen : Bool)
    (h : Numeric (Event.width k) q F A)
    (p : starting (Event.width k) q seen (F 0) ≤ proposed k.val q / (2:ℚ)^192) :
    Checked k q seen := checkedFrom k seen h.certificate p
#print axioms numericBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
