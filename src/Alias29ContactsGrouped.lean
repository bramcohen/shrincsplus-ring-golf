import Alias29ContactsCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Frame
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {u b : ℕ}
  {X : Type} [DecidableEq X] {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ}

abbrev Pay := Count → ℕ → ℕ → (ℕ → Prop) → ℚ

def fees (o : Overlay b g) (f : Frame g) (V : Pay) (h : ℕ) : Reward :=
  fun i n flags => V (o.count.next (Fintype.card H) f.active.card i h) f.active.card n flags

def rowBill (u : ℕ) (o : Overlay b g) (f : Frame g) (detail : ℕ → Bool) (V : Pay) :=
  f.selection b u o * ((16*(radix b:ℚ))^Fintype.card f.Rest / 16^Fintype.card H) *
    combo b (f.atoms (starts u b)) (detail f.active.card) (fees o f V)

theorem groupedIndex (o : Overlay b g) (detail : ℕ → Bool) (V : Pay) :
    (∑ i : Arr g u b, ∑ z, let r := schedule i
      coefficient u o (detail (moving r).card) r *
        V (dest o.count (detail (moving r).card) r) (moving r).card (outcome b r z) (vacant r)) =
    ∑ f : Frame g, rowBill u o f detail V := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro f _
  rw [rowBill,←f.grouped]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  simp only [schedule,dest,f.movingEq,fees]

theorem groupedPhysical
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : ℕ → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Pay) (hv : ∀ s t n flags, 0 ≤ V s t n flags)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) *
        V o'.count (moving r).card (outcome b r z) (vacant r)) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
      (∏ j, M j) * ∑ a : Frame g, rowBill u o a detail V := by
  rw [←groupedIndex]
  exact replay hu hw hp hb old o (fun r => detail (moving r).card) f hf
    (fun state r z => V state (moving r).card (outcome b r z) (vacant r))
    (fun _ _ _ => hv ..) next

theorem normalizedBill (o : Overlay b g) (f : Frame g) (detail : ℕ → Bool) (V : Pay) :
    rowBill u o f detail V / (radix b:ℚ)^Fintype.card H =
      f.selection b u o * combo b (f.atoms (starts u b)) (detail f.active.card) (fees o f V) /
        (16*(radix b:ℚ))^f.active.card := by
  have nz : (0:ℚ) < radix b := by unfold radix; split_ifs <;> norm_num
  have a : Fintype.card f.Act = f.active.card := Fintype.card_coe _
  rw [rowBill,f.cardEq,←a,pow_add,pow_add,mul_pow,mul_pow]
  field_simp
#print axioms groupedPhysical
#print axioms normalizedBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
