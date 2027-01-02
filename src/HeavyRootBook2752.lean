import HeavyRootTariff2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

open _root_.Uniform2752.Heavy.Middle.Contact

structure Table (X C : Type) [Fintype X] [DecidableEq X] (p : Plan) (n : ℕ) (G : ℚ) where
  scheme : Scheme X C
  pre : List (Menu scheme)
  post : List (Menu scheme)
  first : Menu scheme
  E : X → X → Prop
  b : X → ℚ
  P : X → ℚ
  d : X → ℚ
  e : X → X → ℚ
  R : Finset X
  hb : ∀ x, 0 ≤ b x
  hd : ∀ x, 0 ≤ d x
  he : ∀ x y, 0 ≤ e x y
  price : ∀ x, finalBase (post.map Menu.root)
    (fun y => finalBase (pre.map Menu.root) b y + d y) x ≤ P x
  ordinary : ∀ w ∈ pre.map Menu.root ++ post.map Menu.root, ∀ J,
    acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x
  heads : jointHeads first.root P d
  common : ∀ w ∈ pre.map Menu.root ++ first.root :: post.map Menu.root, w.edge = e
  sinks : Sinks p n ≃ ↥R
  guard : ∀ i, P (sinks (.inl i)).val ≤ G/2048
  arrive : ∀ z i, P (sinks (.inr ⟨z,i⟩)).val ≤
    (((p z).slots - (p z).incoming - i.val : ℕ) : ℚ)/2048

namespace Table
variable {p : Plan} {n : ℕ} {G : ℚ} (t : Table X C p n G)

def product := ((t.pre.map Menu.root ++ t.post.map Menu.root).map Root.H).prod

variable {I : Type} (T : Finset I) (P : I → C → Prop) (μ A : I → ℚ)

theorem charge (L : Type) [Fintype L] (len : ℕ) (β : ℚ) (hβ : 0 ≤ β)
    (pos : ∀ i ∈ T, 0 ≤ μ i)
    (marker : ∀ i ∈ T, A i ≤ score t.scheme (P i) t.first)
    (other : ∀ i ∈ T, ∀ a ∈ t.pre ++ t.post, 1 ≤ score t.scheme (P i) a)
    (records : ∀ l ∈ choices t.scheme (t.pre ++ t.first :: t.post).reverse,
      (passing T P l).Nonempty →
        Recorded t.scheme t.E t.b t.e t.R (bits p * (β / 2^len)) T P μ L l) :
    (∑ i ∈ T, μ i * A i) ≤
      (β * t.first.root.H * (G/2048)^n) * t.product * (∏ z, (p z).rate) / 2^len := by
  have hu : 0 ≤ bits p * (β / 2^len) :=
    mul_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
  refine le_trans (roots t.scheme t.E T P μ A t.pre t.post t.first
    (cap t.E t.b t.e t.R (bits p * (β / 2^len))) pos marker other ?_)
    (tariff _ _ _ t.E t.b t.P t.d t.e t.R t.hb t.hd t.price t.ordinary t.heads t.common
      p n len G β hβ t.sinks t.guard t.arrive)
  exact fun l hl => cap_list t.scheme t.E t.b t.e t.R _ T P μ t.hb t.he hu l (records l hl)

end Table
end Codes

#print axioms Codes.Table.charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
