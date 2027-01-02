import Alias29ContactsPairDuty
import Alias29ContactsBind
import Alias29ContactsPairEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
section
variable {H : Type} (p : H → Path) (w : Path) (b : ℕ)
def hitDigit (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) (i : Fin 4) :=
  ∃ j, vec b a i < offerAt b ((r j).run.atom 1) (z j) i

def matchesMask (mask : Mask) (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) :=
  ∀ i : Fin 4, hitDigit b r z a i ↔ i ∉ mask

def digitMask (mask : Mask) (z : H → Fin (radix b)) (a : Fin (radix b)) :=
  ∀ i : Fin 4, Direct (paths p) w (fun j => digitAt b (z j)) (digitAt b a) (4*b+i.val) ↔ i ∉ mask

theorem oneDigit {r : H → Choice} (m : ∀ j, Choice.Matches (p j) w (4*b) (r j))
    (z : H → Fin (radix b)) (a : Fin (radix b)) (i : Fin 4) :
    Direct (paths p) w (fun j => digitAt b (z j)) (digitAt b a) (4*b+i.val) ↔
    hitDigit b r z a i := by
  let d : H → Fin (radix b) → Draw := fun j t => ⟨p j,digitAt b t⟩
  have k (j : H) :
      offer d w (4*b) (fun _ => cap b) j (z j) = offerAt b ((r j).run.atom 1) (z j) :=
    (modelDirect d w b j (z j) 1 ((r j).run) (z j) (m j).1 (fun _ => rfl)).2
  have h := Paths.bounded b a (4*b+i.val)
  simp only [hitDigit,←k,offer,d,vec,Direct,GoodSend,Visited,paths]
  constructor
  · rintro (⟨j,t⟩|⟨j,t,e⟩)
    · exact ⟨j,by rw [if_pos t];omega⟩
    exact ⟨j,by split <;> omega⟩
  rintro ⟨j,e⟩
  split at e
  · exact Or.inl ⟨j,by assumption⟩
  split at e
  · exact Or.inr ⟨j,by assumption,by omega⟩
  omega

theorem allDigits {r : H → Choice} (m : ∀ j, Choice.Matches (p j) w (4*b) (r j))
    (mask : Mask) (z : H → Fin (radix b)) (a : Fin (radix b)) :
    digitMask p w b mask z a ↔ matchesMask b mask r z a := by
  simp only [digitMask,matchesMask,oneDigit p w b m]

theorem stripMask (mask : Mask) (t : Fin 11) (z : Strip H) (v : Vector11) :
    (∀ i : Fin 4, Direct (paths p) w (stripDigits z) (Paths.ordinary v) (4*t.val+i.val) ↔ i ∉ mask) ↔
      digitMask p w t.val mask (z t) (v t) := by
  rw [digitMask]
  apply forall_congr'
  intro i
  simp only [Direct,GoodSend,stripDigits,ordinaryAt _ _ t (show (4*t.val+i.val)/4=t.val by omega)]

#print axioms stripMask
#print axioms allDigits
end

abbrev Marks (H : Type) := (H → Choice) → H → Bool
def safe {H : Type} (mark : Marks H) :=
  ∀ (r : H → Choice) j, Available (r j).radius ((r j).shape.finalBit-1) (mark r j)
def afterwards {H : Type} (b : ℕ) (g : H → Status) (mark : Marks H) (r : H → Choice) :=
  fun j => (g j).after b (r j) (mark r j)

def needMask (incoming : Bool) (d : Mask) : Mask :=
  univ.filter (fun i : Fin 4 => if i.val=0 then incoming=true else (⟨i.val-1,by omega⟩:Fin 4) ∈ d)
def pending (d : Mask) := decide ((3:Fin 4) ∈ d)
def paid (seen : Bool) (d : Mask) := seen || decide d.Nonempty

variable {X H : Type} [Fintype H] [DecidableEq H]
def realWord (w : Path) (b : ℕ) (m d : Mask) (f : (H → Path) → ℚ)
    (a : H → Path) (z : H → Fin (radix b)) :=
  if Duties w (4*b) m a then avg (fun t => Masks.ind (digitMask a w b d z t)) * f a else 0

def quoteWord (b : ℕ) (d : Mask) (F : (H → Status) → ℚ) (g : H → Status)
    (mark : Marks H) (r : H → Choice) (z : H → Fin (radix b)) :=
  avg (fun t => Masks.ind (matchesMask b d r z t)) * F (afterwards b g mark r)

theorem nonnegAvg {A : Type} [Fintype A] (q : A → Prop) :
    0 ≤ avg (fun x => Masks.ind (q x)) := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x _;unfold Masks.ind;split <;> norm_num

variable {p : X → Path} {u b : ℕ} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Status}

def Advances (p : X → Path) (key : X → Fin u) (w : Path) (b : ℕ)
    (f : (H → Path) → ℚ) (F : (H → Status) → ℚ) : Prop :=
  ∀ (T : H → Finset X) (N : H → ℚ) (q : H → Status),
    (∀ j, ∀ x ∈ T j, ((p x).site 0).val < u) →
    (∀ j, History p key w (T j) b (N j) (q j)) →
    (∑ x ∈ Fintype.piFinset T, f (p ∘ x)) ≤ (∏ j, N j) * F q

theorem oneStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (d m : Mask) (mark : Marks H) (ok : safe mark)
    {f : (H → Path) → ℚ} {F : (H → Status) → ℚ}
    (lo : ∀ a, 0≤f a) (hi : ∀ a, 0≤F a)
    (next : Advances p key w (b+1) f F) :
    Advances p key w b (fun a => avg (realWord w b m d f a))
      (fun g => jointSum g u b (flipWord w (4*b)) m mark (quoteWord b d F g mark) /
        (radix b:ℚ)^Fintype.card H) := by
  intro S M g hp old
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine dutyJoint hu hw hp hb old mark nz ok
    (fun x z => realWord w b m d f (p ∘ x) z) ?_ ?_ (quoteWord b d F g mark) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _)
  intro r T N sub _ model h z
  let c := avg (fun t => Masks.ind (matchesMask b d r z t))
  have v := next T N _ (fun j x hx => hp j x (sub j hx)) h
  rw [quoteWord,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)

#print axioms oneStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
