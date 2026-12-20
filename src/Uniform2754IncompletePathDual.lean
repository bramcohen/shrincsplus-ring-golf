import Uniform2754HighSourceOrbitFirstScreen
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

theorem excess (w m y c : ℕ) (le : y ≤ c) :
    m*y ≤ w*y + (m-w)*c := by
  have h := Nat.mul_le_mul_right y (show m ≤ w+(m-w) by omega)
  rw [Nat.add_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

theorem one (E : Finset Site) (r h m w c : ℕ) (a : Fin q)
    (cap : counts (mark E) h (send p r a) ≤ c) :
    w * counts (mark (univ \ E)) h (send p r a) + m * counts (mark E) (h+1) (p.pos a r) ≤
    w * 2^h + m * counts (mark E) h (p.pos a (r+1)) + (m-w)*c := by
  have s := counted (mark E) (p.dir a r) h (p.pos a r)
  rw [←p.follows] at s
  change _ + counts (mark E) h (send p r a) = _ at s
  rw [←s,Nat.mul_add,←countAll E h (send p r a),Nat.mul_add]
  have u := excess w m _ c cap
  omega

theorem all (E : Finset Site) (r h m w c : ℕ)
    (cap : ∀ a, counts (mark E) h (send p r a) ≤ c) :
    (∑ a, w * counts (mark (univ \ E)) h (send p r a)) + rebate p E r (h+1) m ≤
    q*(w*2^h) + rebate p E (r+1) h m + q*((m-w)*c) := by
  have s := sum_le_sum (s:=univ) fun a _ => one p E r h m w c a (cap a)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,card_univ,Fintype.card_fin] at s
  exact s

#print axioms all
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
