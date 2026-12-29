import Uniform2752InteriorBandFrameTable
import Uniform2752InteriorBandStaged

/-! First-root payment with the proved direct tables. Only the
interior residual remains in the nontriple price hypothesis. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open BandSites RootElim
noncomputable section
namespace Frame

variable {ι : Type} [Fintype ι] {f : Frame} {L : Layout ι} {x : ι → Arc}
  {S : Finset ι} {a : ι → ℚ} {y : ι}

variable {D : Finset Slot} {fee r : ℚ} {H : Slot → ℚ} {P : ι → ℚ}

def quote (f : Frame) (triple : Bool) (b : Site) : ℚ :=
  let n := f.offset b
  if triple then tripleDirect n else direct n + 26 * Columns.rho n

theorem quote_nonneg (f : Frame) (triple : Bool) (b : Site) : 0 ≤ f.quote triple b := by
  cases triple
  · exact add_nonneg (direct_nonneg _) (mul_nonneg (by norm_num) (Columns.rho_nonneg _))
  exact triple_nonneg _

def Destinations (f : Frame) (L : Layout ι) (D : Finset Slot) : Prop :=
  ∀ c, L.model.ok D c → ∀ y ∈ L.model.nonheads D c, f.Allowed (L.atSite y)

def Payment (f : Frame) (L : Layout ι) (D : Finset Slot) (triple : Bool) (fee r : ℚ) : Prop :=
  ∀ c, L.model.ok D c → ∀ K ⊆ L.model.nonheads D c,
    ∑ cv ∈ univ.filter (L.model.compat L.first D c) with
      Model.heads (L.model.nonheads D c) cv = K,
      L.coeff L.first cv.1 * Model.falling r 2048 cv.1.card *
        ∏ y ∈ K, L.model.edge (cv.2 y) y ≤ fee * ∏ y ∈ K, f.quote triple (L.atSite y) / 2048

theorem triple_payment (h : L.model.Hyp H P) (dst : f.Destinations L D)
    (rep : ∀ m ∈ L.model.Mon L.first, f.Represents L x m ∧ m.image x ⊆ Direct.early)
    (pay : ∑ m ∈ L.model.Mon L.first, L.model.baseCost L.first r m ≤ fee) :
    f.Payment L D true fee r := by
  intro c ok K sub
  refine Model.direct_payment (M := L.model) (v := L.first) (I := D) (K := K)
    (a := fun _ => 1) (d := fun y => f.quote true (L.atSite y))
    h c r (fun _ => le_rfl) (fun _ => quote_nonneg _ _ _) ?_ ?_
  · exact fun m hm y hy => (rep m hm).1.triple (dst c ok y (sub hy)) (rep m hm).2
  simpa using pay

theorem mixed_payment (h : L.model.Hyp H P) (dst : f.Destinations L D)
    (T : Finset ι) (a1 : ∀ i, 1 ≤ a i)
    (rep : ∀ m ∈ L.model.Mon L.first, f.Represents L x (m ∩ T) ∧
      (m ∩ T).image x ⊆ donors ∧ ∀ i ∈ m ∩ T, a i = surcharge (x i))
    (pay : ∀ c, L.model.ok D c → ∀ W ⊆ L.model.nonheads D c,
      ∑ m ∈ L.model.Mon L.first, L.model.baseCost L.first r m *
        (∏ i ∈ m, a i) * L.model.residual a (m \ T) W ≤
        fee * ∏ y ∈ W, 26 * Columns.rho (f.offset (L.atSite y)) / 2048) :
    f.Payment L D false fee r := by
  intro c ok K sub
  refine Model.first_payment (M := L.model) (v := L.first) (I := D) (K := K) (D := T)
    (d := fun y => direct (f.offset (L.atSite y)))
    (u := fun y => 26 * Columns.rho (f.offset (L.atSite y))) h c r a1
    (fun _ => direct_nonneg _) ?_ (fun W hw => pay c ok W (hw.trans sub))
  intro m hm y hy
  obtain ⟨p,t,b⟩ := rep m hm
  exact p.discounted (dst c ok y (sub hy)) t b

#print axioms triple_payment
#print axioms mixed_payment
end Frame
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
