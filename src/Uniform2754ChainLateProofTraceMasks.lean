import Uniform2754ChainLateProofTraceBlocks

/-! Pack per-date rank tests into four-date masks. An empty eligibility
set at the terminal date gives a vacuous failure test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset Reentry.Paired Paths Alive.RankMask
open scoped Classical
noncomputable section
variable {n : ℕ}

def localDates (b : Fin 11) (P : ℕ → Prop) :=
  univ.filter fun d : Fin 4 => P (4*b.val + d.val)

def helperMask (A : ℕ → Finset (Fin n)) (b : Fin 11) (i : Fin n) :=
  localDates b (fun t => i ∈ A t)

def passes (A : ℕ → Finset (Fin n)) (z : Ranks (Fin n)) (t : ℕ) :=
  ∃ i ∈ A t, Paths.ordinary z.2 t ≤ Paths.ordinary (fun b => z.1 b i) t

def checks (A : ℕ → Finset (Fin n)) (j : ℕ) (z : Ranks (Fin n)) :=
  (∀ t < j, (A t).Nonempty → passes A z t) ∧ ¬passes A z j

theorem localDigit (b : Fin 11) (d : Fin 4) (v : Vector11) :
    Paths.ordinary v (4*b.val+d.val) = digitAt b.val (v b) d.val := by
  rw [Paths.ordinaryAt _ _ b (by omega)]
  unfold digitAt
  rw [show (4*b.val+d.val)%4 = d.val%4 by omega]

theorem maskHit (A : ℕ → Finset (Fin n)) (z : Ranks (Fin n)) (b : Fin 11) (d : Fin 4) :
    Alive.RankMask.covered (digitTest b.val) (helperMask A b) (rowAt b z).2
        (rowAt b z).1 d ↔ passes A z (4*b.val+d.val) := by
  simp only [Alive.RankMask.covered,digitTest,helperMask,localDates,mem_filter,mem_univ,
    true_and,rowAt,passes,localDigit]

def requiredDates (A : ℕ → Finset (Fin n)) (j : ℕ) (b : Fin 11) :=
  localDates b (fun t => t < j ∧ (A t).Nonempty)

def lastDateMask (j : ℕ) (b : Fin 11) := localDates b (fun t => t = j)

theorem maskChecks (A : ℕ → Finset (Fin n)) {j : ℕ} (hj : j < 44) (z : Ranks (Fin n)) :
    checks A j z ↔ ∀ b ∈ (univ : Finset (Fin 11)), blockEvent b (helperMask A b)
      (requiredDates A j b) (lastDateMask j b) (rowAt b z) := by
  simp only [blockEvent,accepts,maskHit,requiredDates,lastDateMask,localDates,
    mem_filter,mem_univ,true_and,forall_const]
  constructor
  · rintro ⟨yes,no⟩ b
    exact ⟨fun _ m => yes _ m.1 m.2,fun _ e => e.symm ▸ no⟩
  · intro all
    constructor
    · intro t lt ne
      let b : Fin 11 := ⟨t/4,by omega⟩
      let d : Fin 4 := ⟨t%4,by omega⟩
      have eq : 4*b.val+d.val = t := by unfold b d; simp; omega
      exact eq ▸ (all b).1 d (by rw [eq]; exact ⟨lt,ne⟩)
    · let b : Fin 11 := ⟨j/4,by omega⟩
      let d : Fin 4 := ⟨j%4,by omega⟩
      have eq : 4*b.val+d.val = j := by unfold b d; simp; omega
      exact eq ▸ (all b).2 d eq

theorem checksPrice (A : ℕ → Finset (Fin n)) {j : ℕ} (hj : j < 44) :
    probability (checks A j) = ∏ b : Fin 11, price (digitTest b.val) (helperMask A b)
      (requiredDates A j b) (lastDateMask j b) := by
  rw [←jointPrice univ (helperMask A) (requiredDates A j) (lastDateMask j)]
  exact congrArg probability (funext fun z => propext (maskChecks A hj z))

#print axioms checksPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
