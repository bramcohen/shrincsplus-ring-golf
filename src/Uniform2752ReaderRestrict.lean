import Uniform2752ReaderSchedule
import Mathlib.Data.Fintype.Sets

/-! ReaderPlacementDesign2752 §4. Extend a finite table by a fixed
outside function. Each restricted step reads the same prefix as the
original schedule and swaps the lifts of its two targets. -/
namespace Uniform2752.Reader.Schedule.Sched
open Uniform2752.Reader.Place
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {D α : Type} [DecidableEq D] (s : Sched D α)
    (B : Finset D) (outside : D → α)

def extend (x : B → α) (d : D) : α :=
  if h : d ∈ B then x ⟨d,h⟩ else outside d

theorem extend_in (x : B → α) (d : B) : extend B outside x d = x d :=
  dif_pos d.property

variable (closed : ∀ d k, s.cls d = some k → d ∈ B) (pos : 0 < s.n)

def base (k : ℕ) : B :=
  if hk : k < s.n then ⟨s.d0 k, closed _ _ (s.hd0 _ hk)⟩
  else ⟨s.d0 0, closed _ _ (s.hd0 _ pos)⟩

def target (k : ℕ) (x : B → α) : B :=
  if hk : k < s.n then ⟨s.tp k (extend B outside x), closed _ _ (s.htp _ hk _)⟩
  else s.base B closed pos k

def restrict : Sched B α where
  n := s.n
  cls d := s.cls d.val
  d0 := s.base B closed pos
  hd0 k hk := by rw [base, dif_pos hk]; exact s.hd0 k hk
  tp := s.target B outside closed pos
  htp k hk x := by rw [target, dif_pos hk]; exact s.htp k hk _
  reads k hk x y h := by
    rw [target, target, dif_pos hk, dif_pos hk]
    apply Subtype.ext
    apply s.reads k hk
    intro d earlier
    by_cases hd : d ∈ B
    · exact (extend_in B outside x ⟨d,hd⟩).trans
        ((h ⟨d,hd⟩ earlier).trans (extend_in B outside y ⟨d,hd⟩).symm)
    · simp only [extend, dif_neg hd]

private theorem swap_lift (u v d : B) :
    (Equiv.swap u v d).val = Equiv.swap u.val v.val d.val := by
  by_cases hu : d = u
  · subst d; simp
  by_cases hv : d = v
  · subst d; simp
  rw [Equiv.swap_apply_of_ne_of_ne hu hv,
    Equiv.swap_apply_of_ne_of_ne (fun e => hu (Subtype.ext e)) (fun e => hv (Subtype.ext e))]

theorem extend_step (k : ℕ) (x : B → α) :
    extend B outside (((s.restrict B outside closed pos).step k).equiv x) =
      (s.step k).equiv (extend B outside x) := by
  funext d
  by_cases hd : d ∈ B
  · let b : B := ⟨d,hd⟩
    rw [show d = b.val from rfl, extend_in]
    by_cases hk : k < s.n
    · have hk' : k < (s.restrict B outside closed pos).n := hk
      rw [step, dif_pos hk', step, dif_pos hk]
      let u := s.target B outside closed pos k x
      let v := s.base B closed pos k
      change x (Equiv.swap u v b) = extend B outside x
        (Equiv.swap (s.tp k (extend B outside x)) (s.d0 k) b.val)
      rw [← extend_in B outside x (Equiv.swap u v b), swap_lift]
      simp only [u, v, target, base, dif_pos hk]
    · have hk' : ¬ k < (s.restrict B outside closed pos).n := hk
      rw [step, dif_neg hk', step, dif_neg hk]
      exact (extend_in B outside x b).symm
  · rw [s.step_off k _ d (fun e => hd (closed _ _ e))]
    simp only [extend, dif_neg hd]

theorem extend_place (m : ℕ) (x : B → α) :
    extend B outside ((s.restrict B outside closed pos).placeUpTo m x) =
      s.placeUpTo m (extend B outside x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [placeUpTo_succ, placeUpTo_succ, extend_step, ih]

end
end Uniform2752.Reader.Schedule.Sched
