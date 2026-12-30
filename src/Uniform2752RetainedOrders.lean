import Uniform2752RetainedPhysical

/-! RetainedContact2752 §2. Work with pairs of a named order and a
completion. Project this finite sum to the output history. The
weight identity applies even when two draws carry the same word. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Layout where
  n : Fin 11 → ℕ
  runs : ℕ
  read : Fin runs → Finset (Fin 4)
  bits : Fin runs → Bits

namespace Layout
variable (l : Layout)

abbrev Order := ∀ z, Equiv.Perm (Fin (l.n z))
abbrev Pad := ∀ i, {u : Bits // ∀ j ∈ l.read i, u j = l.bits i j}
abbrev Choices := l.Order × l.Pad

def share := (∏ z, (1:ℚ) / (l.n z).factorial) * (reads l.read / 16^l.runs)

theorem normalized : ∑ _ : l.Choices, l.share = 1 := by
  have o : (∑ _ : l.Order, ∏ z, (1:ℚ) / (l.n z).factorial) = 1 := by
    let f := fun z (_ : Equiv.Perm (Fin (l.n z))) => (1:ℚ) / (l.n z).factorial
    change (∑ p : l.Order, ∏ z, f z (p z)) = 1
    rw [← Fintype.prod_sum f]
    exact prod_eq_one fun z _ => orders_weight _
  have c := complete_weight l.read l.bits
  rw [Fintype.card_fin] at c
  rw [Fintype.sum_prod_type]
  unfold share
  rw [sum_comm]
  simp only [← sum_mul,o,one_mul]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact c

end Layout

variable {β H : ℚ} {r : Record β H}

structure Encoding (r : Record β H) where
  T : Type
  [ft : Fintype T]
  weight : T → ℚ
  data : T → Layout
  mask : T → r.M
  history : ∀ t, (data t).Choices → r.X
  preserve : ∀ t u, r.out (history t u) = mask t
  physical : ∀ m, r.contribution m = ∑ t with mask t = m, weight t

attribute [instance] Encoding.ft

namespace Encoding
variable (e : Encoding r)

abbrev Named := Σ t, (e.data t).Choices

def targets (u : e.Named) := e.history u.1 u.2

def mass (u : e.Named) := e.weight u.1 * (e.data u.1).share

theorem partition (m : r.M) :
    r.contribution m = ∑ u : e.Named with r.out (e.targets u) = m, e.mass u := by
  rw [e.physical,sum_filter,sum_filter,Fintype.sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  simp only [targets,mass,e.preserve]
  by_cases h : e.mask t = m
  · simp only [h,if_true,← mul_sum,Layout.normalized,mul_one]
  · simp [h]

theorem transport_of_fibers
    (compatible : ∀ x, ∑ u : e.Named with e.targets u = x, e.mass u ≤
      (r.cost x).projected * r.tape x) : transport r := by
  intro m
  rw [e.partition]
  refine le_trans ?_ (sum_le_sum fun x _ => compatible x)
  have map : ∀ u ∈ univ.filter (fun u : e.Named => r.out (e.targets u) = m),
      e.targets u ∈ univ.filter (fun x => r.out x = m) :=
    fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  have eq := sum_fiberwise_of_maps_to map e.mass
  rw [← eq]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun h => h.symm ▸ (mem_filter.mp hx).2


/-- At one output history, recovering the rank assignment and the
ordered list of labels is sufficient. The target sum may include
additional compatible injections. -/
theorem aligned {Y : r.X → Type}
    (terms : ∀ x, Finset (Y x)) (pay : ∀ x, Y x → ℚ)
    (sumT : ∀ x, r.tape x = ∑ y ∈ terms x, pay x y)
    (nn : ∀ x, ∀ y ∈ terms x, 0 ≤ pay x y)
    (code : ∀ x, e.Named → Y x)
    (into : ∀ x u, e.targets u = x → code x u ∈ terms x)
    (recover : ∀ x u v, e.targets u = x → e.targets v = x → code x u = code x v → u = v)
    (weight : ∀ x u, e.targets u = x →
      e.mass u ≤ (r.cost x).projected * pay x (code x u)) : transport r := by
  apply e.transport_of_fibers
  intro x
  let s := univ.filter fun u => e.targets u = x
  have sub : s.image (code x) ⊆ terms x := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact into x u (mem_filter.mp hu).2
  have inj : Set.InjOn (code x) ↑s :=
    fun u hu v hv => recover x u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have pos : 0 ≤ (r.cost x).projected :=
    mul_nonneg (r.cost x).rank_nn (r.cost x).bits_pos.le
  rw [sumT,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun y hy _ => mul_nonneg pos (nn x y hy)))
  rw [sum_image inj]
  exact sum_le_sum fun u hu => weight x u (mem_filter.mp hu).2

end Encoding
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
