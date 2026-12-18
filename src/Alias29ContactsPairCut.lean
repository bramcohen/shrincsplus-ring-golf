import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

abbrev Tail (H : Type) := Bool → (H → Path) → Ranks H → ℚ
abbrev Fee (H : Type) := Bool → (H → Path) → ℚ
abbrev Bill (H : Type) := Bool → (H → Status) → ℚ
variable {H : Type} [Fintype H] [DecidableEq H] (w : Path) (a : H → Path)
def before (b c : ℕ) (incoming : Bool) (r : Ranks H) :=
  (incoming=true → 0<4*c ∧ supply w a (4*c)) ∧
  (∀ t, 4*c ≤ t → t<4*b → covered w a r t ∨ supply w a (t+1))

def request (b : ℕ) (r : Ranks H) :=
  decide (0<b ∧ ¬covered w a r (4*b-1))

def charge (b c : ℕ) (T : Tail H) (incoming : Bool) (r : Ranks H) :=
  if before w a b c incoming r then T (request w a b r) a r else 0

-- At c=b the suffix is charged at the actual incoming flag, irrespective
-- of the rank data in earlier words.
def localFee (b c : ℕ) (T : Tail H) (incoming : Bool) (r : Ranks H) :=
  if before w a b c incoming r then T (if c=b then incoming else request w a b r) a r else 0

structure Residual (b : ℕ) (T : Tail H) (F : Fee H) : Prop where
  positive : ∀ i a r, 0≤T i a r
  unchanged : ∀ i : Fin 11, i.val<b → ∀ e a z r, T e a (put i z r)=T e a r
  bound : ∀ i a, avg (T i a) ≤ F i a

variable {b : ℕ} (hb : b≤11) (i : Fin 11) (hi : i.val<b)
  (z : Row H i) (r : Ranks H) (incoming : Bool)
include hb hi in
theorem splitWord (h : before w a b i.val incoming (put i z r)) :
    ∃ d : Mask, Duties w (4*i.val) (needMask incoming d) a ∧
      digitMask a w i.val d z.1 z.2 ∧ before w a b (i.val+1) (pending d) r ∧
      (if i.val+1=b then pending d else request w a b r) = request w a b (put i z r) := by
  let q := put i z r
  let d := univ.filter (fun j : Fin 4 => ¬covered w a q (4*i.val+j.val))
  have e (j : Fin 4) : j∈d ↔ ¬covered w a q (4*i.val+j.val) := by simp [d]
  refine ⟨d,?_,?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    have v := (mem_filter.mp hj).2
    split at v
    · rename_i eq;rw [eq,Nat.add_zero];exact h.1 v
    have y := h.2 (4*i.val+(j.val-1)) (by omega) (by omega)
    have t := y.resolve_left ((e _).mp v)
    rw [show 4*i.val+(j.val-1)+1=4*i.val+j.val by omega] at t
    exact ⟨by omega,t⟩
  · have y : ∀ j : Fin 4, covered w a q (4*i.val+j.val) ↔ j∉d := by
      intro j;rw [e];simp
    have t := (stripMask a w d i q.1 q.2).mp y
    simpa only [q,put,Function.update_self] using t
  · intro v
    have t := (h.2 (4*i.val+3) (by omega) (by omega)).resolve_left
      ((e 3).mp (of_decide_eq_true v))
    rw [show 4*i.val+3+1=4*(i.val+1) by omega] at t
    exact ⟨by omega,t⟩
  · intro t l u
    have v := h.2 t (by omega) u
    exact v.imp_left (unchanged w a i z r t l (by omega)).mp
  split
  · rename_i p
    have t : 4*b-1=4*i.val+3 := by omega
    simp [request,pending,show 0<b by omega,t,e,q]
  simp only [request,unchanged w a i z r (4*b-1) (by omega) (by omega)]

#print axioms splitWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
