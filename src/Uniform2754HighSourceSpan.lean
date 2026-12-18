import Uniform2754HighSourceWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h a : ℕ}
    {xs : List (Mark H)} {l r : ℤ}

theorem spanBound (e : (profile f p t h).Trail 0 (size h) l r xs)
    (later : ∀ z ∈ xs, a≤z.i) :
    size h ≤ r + xs.length * size (h-a) := by
  induction e with
  | done => simp
  | @take l r z xs u v rest ih =>
    have b := later z (by simp)
    have c := u.1.1
    have g : Cover.L h z.i z.x ≤ r := by simpa [profile] using u.2.1
    have d := (max_le_iff.mp g).2
    have m := size_mono (show h-z.i≤h-a by omega)
    rw [show h-z.i=h-z.i-1+1 by omega,size_succ] at m
    have f' : Cover.R h z.i z.x ≤ r + size (h-a) := by
      apply min_le_of_right_le
      rw [sub_mul,one_mul] at d
      rw [add_mul,one_mul]
      omega
    specialize ih (fun z hz => later z (by simp [hz]))
    simp only [profile] at ih
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

theorem minSpan (e : (profile f p t h).Trail 0 (size h) l r xs) (hr : r=0)
    (later : ∀ z ∈ xs, a≤z.i) :
    2^a < xs.length := by
  cases xs with
  | nil =>
    have g := spanBound e later
    simp [hr] at g
    have := size_pos h
    omega
  | cons z xs =>
    cases e with
    | take u _ rest =>
      have b := later z (by simp)
      have c := u.1.1
      have g : Cover.L h z.i z.x ≤ 0 := by simpa [profile,hr] using u.2.1
      have d := (max_le_iff.mp g).2
      have m := size_mono (show h-z.i≤h-a by omega)
      rw [show h-z.i=h-z.i-1+1 by omega,size_succ] at m
      have f' : Cover.R h z.i z.x < size (h-a) := by
        apply lt_of_le_of_lt (min_le_right _ _)
        have nz : 2*z.x-1 ≤ 0 := le_of_not_gt (fun e => (not_lt_of_ge d) (mul_pos e (size_pos _)))
        have g' : (2*z.x+1)*size (h-z.i-1) ≤ 1*size (h-z.i-1) :=
          mul_le_mul_of_nonneg_right (by omega) (le_trans (by decide) (size_pos _))
        have := size_pos (h-z.i-1)
        omega
      have ih := spanBound rest (a:=a) (fun z hz => later z (by simp [hz]))
      simp only [profile] at ih
      have s : size a * size (h-a) < (xs.length+1:ℤ) * size (h-a) := by
        rw [←size_add,show a+(h-a)=h by omega,add_mul,one_mul]
        omega
      have res := lt_of_mul_lt_mul_right s (le_trans (by decide) (size_pos _))
      unfold size at res
      rw [List.length_cons]
      exact_mod_cast res
#print axioms minSpan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
