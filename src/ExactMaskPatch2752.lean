import ExactMaskReplay2752
namespace Alias29.PairLite.Tape.P1

def patched (q : Nat) (P : PickRow) (R W L : Rates) : Rates :=
  fun w f k x y z =>
    if w || !(P k x y z) then
      if f<3 ∧ k≤q then W true f k 0 0 0 else R true f k 0 0 0
    else if f<3 then L false f k x y z else R false f k x y z

theorem patchLe (q : Nat) (P : PickRow) (R W L : Rates)
    (hw : ∀ f k, f<3 → k≤q → R true f k 0 0 0 ≤ W true f k 0 0 0)
    (hl : ∀ f k x y z, f<3 → P k x y z = true →
      R false f k x y z ≤ L false f k x y z) :
    Below (directOrWide P R) (patched q P R W L) := by
  intro w f k x y t
  unfold directOrWide patched
  split
  · split
    · rename_i h
      exact hw _ _ h.1 h.2
    exact Nat.le_refl _
  · rename_i h
    split
    · rename_i hf
      exact hl _ _ _ _ _ hf (by
        cases e : P k x y t
        · simp [e] at h
        · rfl)
    exact Nat.le_refl _
#print axioms patchLe

def wideOK (q : Nat) (R W : Rates) : Bool :=
  (List.range (q+1)).all fun k => (List.range 3).all fun f =>
    decide (R true f k 0 0 0 ≤ W true f k 0 0 0)

def rowsOK (z : Nat) (R L : Rates) (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun i =>
    let x := (lo+i)/9
    let y := (lo+i)%9
    (List.range 9).all fun t => (List.range 6).all fun k =>
      !(chooseMask z k x y t) || (List.range 3).all fun f =>
        decide (R false f k x y t ≤ L false f k x y t)

theorem rowsOK_join {z : Nat} {R L : Rates} {a b c : Nat}
    (u : rowsOK z R L a b = true) (v : rowsOK z R L b c = true) :
    rowsOK z R L a c = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  by_cases ha : a+i < b
  · exact List.all_eq_true.mp u i (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp v (a+i-b) (List.mem_range.mpr (by omega))
  rw [show b+(a+i-b) = a+i by omega] at e
  exact e
#print axioms rowsOK_join

theorem checkedPatch {q z : Nat} {R W L : Rates}
    (u : wideOK q R W = true) (v : rowsOK z R L 0 81 = true) :
    Below (directOrWide (chooseMask z) R) (patched q (chooseMask z) R W L) := by
  apply patchLe
  · intro f k hf hk
    have a := List.all_eq_true.mp u k (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp a f (List.mem_range.mpr hf))
  intro f k x y t hf hp
  have bounds := of_decide_eq_true hp
  obtain ⟨hk,hx,hy,ht,_⟩ := bounds
  have a := List.all_eq_true.mp v (9*x+y) (List.mem_range.mpr (by omega))
  rw [show (0+(9*x+y))/9 = x by omega, show (0+(9*x+y))%9 = y by omega] at a
  have b := List.all_eq_true.mp a t (List.mem_range.mpr ht)
  have c := List.all_eq_true.mp b k (List.mem_range.mpr hk)
  simp only [hp, Bool.not_true, Bool.false_or] at c
  exact of_decide_eq_true (List.all_eq_true.mp c f (List.mem_range.mpr hf))
#print axioms checkedPatch

theorem patchStep {q D n z : Nat} {K : Program} {B W L : Rates}
    (p : K (10-n) = chooseMask z) (h : Below (play K q D n) B)
    (u : wideOK q (joinedStep 16 (10-n) q D B) W = true)
    (v : rowsOK z (joinedStep 16 (10-n) q D B) L 0 81 = true) :
    Below (play K q D (n+1))
      (patched q (chooseMask z) (joinedStep 16 (10-n) q D B) W L) := by
  rw [play, p]
  have s := stepMono h 16 (10-n) q D
  rw [← joinedStepEq] at s
  intro w f k x y t
  exact le_trans (keepMono (chooseMask z) s w f k x y t)
    (checkedPatch u v w f k x y t)
#print axioms patchStep

end Alias29.PairLite.Tape.P1
