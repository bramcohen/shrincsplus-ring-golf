import Uniform2754IncompletePath

namespace Uniform2754.IncompletePath
open IncompletePhase

variable {q : ℕ} {Tg : ℕ → ℕ → ℕ} {snd : ℕ → Qp} {T : Qp}

structure Steps (q : ℕ) (Tg : ℕ → ℕ → ℕ) (snd : ℕ → Qp) (T : Qp)
    (P : ℕ → Qp → Prop) : Prop where
  direct : ∀ t, 1 ≤ t → t ≤ 44 → P t (base T q t)
  next : ∀ t h, 1 ≤ t → 1 ≤ h → h ≤ 11 → t+h ≤ 44 →
    (t-1)/4 < (t+h-1)/4 → ∀ v, P (t+h) v → P t (hop q Tg snd (t+h) h v)

namespace Steps
variable {P : ℕ → Qp → Prop}

theorem atLevel (s : Steps q Tg snd T P) {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 44)
    (L : List Qp) (tail : ∀ j < 44-t, P (t+(j+1)) (L.getD j (0,1))) :
    P t (pathAt q Tg snd T t L) := by
  unfold pathAt
  generalize eq : List.range (min 11 (44-t)) = js
  have small : ∀ j ∈ js, j < min 11 (44-t) := by
    subst js
    exact fun j h => List.mem_range.mp h
  clear eq
  generalize b : base T q t = best
  have init : P t best := b ▸ s.direct t lo hi
  clear b
  induction js generalizing best with
  | nil => exact init
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih (fun i h => small i (List.mem_cons_of_mem _ h))
    have le := small j (List.mem_cons_self ..)
    split
    · exact init
    unfold qmin
    split
    · exact init
    exact s.next t (j+1) lo (by omega) (by omega) (by omega) (by omega) _ (tail j (by omega))

theorem all (s : Steps q Tg snd T P) (k : ℕ) (hk : k ≤ 43) :
    ∀ j ≤ k, P (44-k+j) ((pathL q Tg snd T k).getD j (0,1)) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact s.atLevel (t:=44) (by decide) le_rfl [] (by intro i h; omega)
  | succ k ih =>
    intro j hj
    specialize ih (by omega)
    cases j with
    | zero =>
      rw [show 44-(k+1)+0 = 43-k by omega]
      apply s.atLevel (by omega) (by omega) (pathL q Tg snd T k)
      intro i h
      rw [show 43-k+(i+1) = 44-k+i by omega]
      exact ih i (by omega)
    | succ j =>
      rw [show 44-(k+1)+(j+1) = 44-k+j by omega]
      exact ih j (by omega)

theorem pathRule (s : Steps q (tgt q) send tRet P) {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 44) :
    P t (path q t) := by
  have h := s.all 43 le_rfl (t-1) (by omega)
  rw [show 44-43+(t-1) = t by omega] at h
  exact h

#print axioms pathRule
end Steps
end Uniform2754.IncompletePath
