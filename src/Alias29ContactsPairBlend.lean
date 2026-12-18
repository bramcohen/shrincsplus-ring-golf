import Alias29ContactsPairUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {f : Fin 4 → Bool} {g : H → Status} {m : Mask}
def untagged (s : Status) (u b : ℕ) (r : Choice) :=
  if r.radius=2 then 0 else cost s u b false r
def mass (g : H → Status) (u b : ℕ) (r : H → Choice) :=
  ∏ j, cost (g j) u b false (r j)
def narrow (g : H → Status) (u b : ℕ) (r : H → Choice) :=
  ∏ j, untagged (g j) u b (r j)
def tagOf (m : Mask) (r : H → Choice) : ℕ :=
  if m.Nonempty then 2 else if has r 2 then 1 else 0

theorem narrowEq (g : H → Status) (u b : ℕ) (r : H → Choice) :
    narrow g u b r = if has r 2 then 0 else mass g u b r := by
  split
  · rename_i h
    obtain ⟨j,e⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [untagged,e])
  rename_i h
  apply prod_congr rfl
  intro j _
  exact if_neg fun e => h ⟨j,e⟩

def blend (m : Mask) (p q : ℚ) (F : ℕ → ℚ) :=
  if m.Nonempty then (p+q)/8 * F 2 else q * F 0 + (p-q)/2 * F 1

theorem blendEq {a : Labeling m H} (x : Choices g u b f (role a)) (F : ℕ → ℚ) :
    (∏ j, cost (g j) u b (defer (picked x) j) (picked x j)) * F (tagOf m (picked x)) =
      blend m (mass g u b (picked x)) (narrow g u b (picked x)) F := by
  have p := productCoupon (picked x) g u b (onlyFour x)
  rw [narrowEq,blend,tagOf,mass,←p]
  simp only [couponFactor,actualFour,Nat.cast_ofNat]
  split_ifs <;> ring

def jointly (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (F : (H → Choice) → (H → Fin (radix b)) → ℕ → ℚ) :=
  ∑ a : Labeling m H, ∑ i : Choices g u b f (role a), ∑ z, let r := picked i
    blend m (mass g u b r) (narrow g u b r) (F r z)

theorem jointBlend (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (F : (H → Choice) → (H → Fin (radix b)) → ℕ → ℚ) :
    jointSum g u b f m defer (fun r z => F r z (tagOf m r)) = jointly g u b f m F := by
  simp only [jointSum,jointly,blendEq]

#print axioms jointBlend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
