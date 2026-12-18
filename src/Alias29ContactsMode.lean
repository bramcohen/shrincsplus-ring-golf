import Alias29ContactsSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Mode
open Finset Contacts Paths _root_.Short2755.Primary.RootGame.Alias29.Reentry.Frame
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
  (f : Frame g) (s b : ℕ)

def rebate (tag : ℕ → Bool) (V : Reward) : Reward :=
  fun i n flags => V i n flags / (if tag i then 2 else 1)

def splitCharge (tag : ℕ → Bool) (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → Reward) :=
  adjusted (tag (Reentry.survivors r)) r * V (hit true r) (Reentry.survivors r) (outcome b r z) (vacant r)

omit [DecidableEq H] in
theorem detailedCharge (tag : ℕ → Bool) (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → Reward) :
    splitCharge b tag r z V =
      rawBill b 0 r z (V 0) + (rawBill b 2 r z (rebate tag (V 1)) - rawBill b 0 r z (rebate tag (V 1))) := by
  cases e : tag (Reentry.survivors r) <;> by_cases t : hasWide r <;>
    simp [splitCharge,rawBill,adjusted,hit,t,blankCopies,rebate,e] <;> ring

def combo (b : ℕ) (l : ℕ → H → List Atom) (detail : ℕ → Bool) (V : ℕ → Reward) :=
  activeBill b (l 0) (V 0) +
    (activeBill b (l 2) (rebate detail (V 1)) - activeBill b (l 0) (rebate detail (V 1)))

theorem collapse (detail : ℕ → Bool) (V : ℕ → Reward) :
    (∑ i : f.Pick s, ∑ z, splitCharge b detail (f.emit s i) z V) =
      (16*(radix b:ℚ))^Fintype.card f.Rest * combo b (f.atoms s) detail V := by
  simp only [detailedCharge,sum_add_distrib,sum_sub_distrib,
    rawCollapse,combo]
  ring

theorem grouped (u : ℕ) (o : Overlay b g) (detail : ℕ → Bool) (V : ℕ → Reward) :
    (∑ i : f.Pick s, ∑ z, let r := f.emit s i
      coefficient u o (detail (Reentry.survivors r)) r * V (hit true r) (Reentry.survivors r) (outcome b r z) (vacant r)) =
    f.selection b u o * ((16*(radix b:ℚ))^Fintype.card f.Rest / 16^Fintype.card H) *
      combo b (f.atoms s) detail V := by
  calc
    _ = (f.selection b u o / 16^Fintype.card H) *
        (∑ i : f.Pick s, ∑ z, splitCharge b detail (f.emit s i) z V) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      dsimp only
      rw [coefficient,f.priceEq,splitCharge]
      ring
    _ = _ := by rw [collapse];ring
end
end Short2755.Primary.RootGame.Alias29.Reentry.Mode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Mode
open Finset Contacts Paths _root_.Short2755.Primary.RootGame.Alias29.Reentry.Frame
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {u b : ℕ}
  {X : Type} [DecidableEq X] {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ}

abbrev Pay := Count → ℕ → ℕ → ℕ → (ℕ → Prop) → ℚ

def fees (o : Overlay b g) (f : Frame g) (tag : ℕ → Bool) (V : Pay) (h : ℕ) : Reward :=
  fun i n flags => V (o.count.next (Fintype.card H) f.active.card i (if tag i then h else 0)) h f.active.card n flags

def rowBill (u : ℕ) (o : Overlay b g) (f : Frame g) (detail : ℕ → ℕ → Bool) (V : Pay) :=
  f.selection b u o * ((16*(radix b:ℚ))^Fintype.card f.Rest / 16^Fintype.card H) *
    combo b (f.atoms (starts u b)) (detail f.active.card) (fees o f (detail f.active.card) V)

theorem groupedIndex (o : Overlay b g) (detail : ℕ → ℕ → Bool) (V : Pay) :
    (∑ i : Arr g u b, ∑ z, let r := schedule i
      coefficient u o (detail (moving r).card (Reentry.survivors r)) r *
        V (dest o.count (detail (moving r).card (Reentry.survivors r)) r) (hit true r) (moving r).card (outcome b r z) (vacant r)) =
    ∑ f : Frame g, rowBill u o f detail V := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro f _
  rw [rowBill,←grouped]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  simp only [schedule,dest,f.movingEq,fees]
  cases detail f.active.card (Reentry.survivors (f.emit (starts u b) i)) <;> simp [hit]

theorem groupedPhysical
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : ℕ → ℕ → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Pay) (hv : ∀ s h t n flags, 0 ≤ V s h t n flags)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) *
        V o'.count (hit true r) (moving r).card (outcome b r z) (vacant r)) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
      (∏ j, M j) * ∑ a : Frame g, rowBill u o a detail V := by
  rw [←groupedIndex]
  exact replay hu hw hp hb old o (fun r => detail (moving r).card (Reentry.survivors r)) f hf
    (fun state r z => V state (hit true r) (moving r).card (outcome b r z) (vacant r))
    (fun _ _ _ => hv ..) next

theorem normalizedBill (o : Overlay b g) (f : Frame g) (detail : ℕ → ℕ → Bool) (V : Pay) :
    rowBill u o f detail V / (radix b:ℚ)^Fintype.card H =
      f.selection b u o * combo b (f.atoms (starts u b)) (detail f.active.card) (fees o f (detail f.active.card) V) /
        (16*(radix b:ℚ))^f.active.card := by
  have nz : (0:ℚ) < radix b := by unfold radix; split_ifs <;> norm_num
  have a : Fintype.card f.Act = f.active.card := Fintype.card_coe _
  rw [rowBill,f.cardEq,←a,pow_add,pow_add,mul_pow,mul_pow]
  field_simp
#print axioms groupedPhysical
#print axioms normalizedBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Mode
