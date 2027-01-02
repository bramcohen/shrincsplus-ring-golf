import Uniform2752InteriorJointWordOwners

/-! JointWordOwners2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {k : Fin 3} {q : ℕ} (I : Finset (Fin q)) (R : Core k)
variable {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
  (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)

def tapePiece (o : Outside k q) (i : J) : Bits (D.len i) :=
  fun j => let x := o.1 (D.label i)
           lastBit (x.2.1.1,x.1.2) (D.slot ⟨i,j⟩).2

def passesWords (o : Outside k q) : Prop :=
  o.2.1 = R ∧ (∀ l, (o.1 l).1.1 = R.1 ↔ l ∈ I) ∧
    ∀ i, W i (o.1 (D.label i)).1.1 (tapePiece D o i)

def wordRest (a : ℚ) (o : Outside k q) : ℚ := if passesWords I R D W o then a else 0

theorem wordCover (a : ℚ) :
    OriginalCover D (wordRest I R D W a) (ownerWord D W) (wordBase I R a) := by
  intro o
  change wordRest I R D W a o ≤
    (∏ i, if W i (o.1 (D.label i)).1.1 (tapePiece D o i) then (1:ℚ) else 0) *
      ((∏ l, ownerHit I R l (o.1 l).1.1) * (if o.2.1 = R then a else 0))
  have indicator {X : Type} [Fintype X] (P : X → Prop) :
      (∏ i, if P i then (1:ℚ) else 0) = if ∀ i, P i then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun i _ => if_pos (h i)
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  unfold ownerHit wordRest passesWords
  rw [indicator (fun i => W i (o.1 (D.label i)).1.1 (tapePiece D o i)),
    indicator (fun l => (o.1 l).1.1 = R.1 ↔ l ∈ I)]
  split_ifs <;> simp_all

theorem wordMean (g : Draw q) (off : ∀ a r, centersAt k a r 0 ≠ I → g a r = 0)
    (a : ℚ) {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i t v, 0 ≤ test i t v)
    (vectors : ∀ o x r, Function.uncurry g ((splitAll k q).symm (o,x,r)) ≤
      (∏ i, test i (r i) (fun u => x (label o i u) i)) * wordRest I R D W a o) :
    startMean k I g ≤ wordConstant I R D W a / ((16*2^k.val : ℚ)*2^44) *
      (∏ l, firstFactor I R (wordFactor D W) l) *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) :=
  intervalMean I R (wordFactor D W) g off _ label inj test nn _ vectors
    D (ownerWord D W) (wordBase I R a) (wordCover I R D W a)
    (fun x => (wordsPaid I R D W a x).le)

#print axioms wordCover
#print axioms wordMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
