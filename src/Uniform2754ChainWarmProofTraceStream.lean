import Uniform2754ChainWarmProofTraceLight

namespace WarmCore.Intake.Light
namespace Stream

/-- Cache a finite rectangular slice. Read everything else from the
    original input. Thus legal joins require no assumption about padding. -/
def patch (q : Nat) (r cached : Bank) : Bank := fun l i g F G =>
  if l < 10 ∧ l+i+g ≤ q ∧ F ≤ min i 1 ∧ G ≤ min g 1 then cached l i g F G
  else r l i g F G

def scan (q : Nat) (r cached : Bank) (l : Nat) :=
  (List.range (q-l+1)).all fun i =>
    (List.range (q-l-i+1)).all fun g =>
      (List.range (min i 1+1)).all fun F =>
        (List.range (min g 1+1)).all fun G =>
          r l i g F G == cached l i g F G

theorem checked {q : Nat} {r cached : Bank}
    (h : (List.range 10).all (scan q r cached) = true) :
    patch q r cached = r := by
  funext l i g F G
  unfold patch
  split
  · rename_i hl
    obtain ⟨a,b,c,d⟩ := hl
    have h1 := List.all_eq_true.mp h l (List.mem_range.mpr a)
    unfold scan at h1
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 g (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 F (List.mem_range.mpr (by omega))
    have h5 := List.all_eq_true.mp h4 G (List.mem_range.mpr (by omega))
    exact (eq_of_beq h5).symm
  · rfl

def nextLoss (s : Setup) (n : Nat) (w : Occupancy) (r : Bank)
    (debt : Nat → Nat) (k : Nat) : Nat :=
  gross (reject (clip s.late r) r) s.q k + transfer s.q (s.stage n) w debt k

def limits (s : Setup) (n : Nat) (w : Occupancy) : Bool :=
  let ab := Setup.age s.u n
  guards s.q ab.1 ab.2 w (bounds (s.stage n))

structure Saved (s : Setup) (n : Nat) (w : Occupancy) (debt : Nat → Nat) : Prop where
  passed : ∀ j, j < n → s.test j = true
  seen : w = s.state n
  costs : debt = s.old n

theorem beginAt (s : Setup) : Saved s 0 (s.state 0) (s.old 0) := by
  exact ⟨fun j h => False.elim (Nat.not_lt_zero j h),rfl,rfl⟩

theorem extend {s : Setup} {n : Nat} {w : Occupancy} {debt : Nat → Nat}
    (h : Saved s n w debt) {cached : Bank}
    (ht : limits s n w = true)
    (hc : (List.range 10).all (scan s.q (s.rank n w) cached) = true) :
    let r := patch s.q (s.rank n w) cached
    Saved s (n+1) (clip s.late r) (nextLoss s n w r debt) := by
  dsimp only
  rw [checked hc,h.seen,h.costs]
  refine ⟨?_,by rw [Setup.state],?_⟩
  · intro j hj
    by_cases he : j=n
    · rw [he]
      rw [h.seen] at ht
      exact ht
    exact h.passed j (by omega)
  · funext k
    rw [Setup.old,Setup.state]
    rfl

#print axioms extend
