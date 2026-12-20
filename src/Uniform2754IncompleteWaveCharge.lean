import Uniform2754IncompleteWavePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a b B : ℕ} {u s L : Finset (Fin n)} {e : Shape n}

def Late (e : Shape n) (L : Finset (Fin n)) := ∀ i ∈ L, 4 ≤ (e.2 i).lag

theorem lagProduct (mono : Monotone (R.up u.card)) (c : Checks R)
    (hi : u.card ≤ 28) (ne : u.card ≠ 1) (late : Late e L) :
    (∏ i ∈ u, lagPrice R u.card a (e.2 i).lag) ≤
      (factor R u.card (4-a) (u ∩ L).card 0 : ℚ) := by
  rw [←discountFour,←prod_sdiff (show u ∩ L ⊆ u from inter_subset_left)]
  have h : (∏ i ∈ u \ (u ∩ L), lagPrice R u.card a (e.2 i).lag) ≤ 1 := by
    apply prod_le_one (fun i _ => by unfold lagPrice; positivity)
    intro i m
    have pos := card_pos.mpr ⟨i,(mem_sdiff.mp m).1⟩
    exact (lagLe mono (Nat.zero_le _)).trans_eq (discountZero c (by omega) hi)
  refine (mul_le_of_le_one_left (by unfold lagPrice; positivity) h).trans ?_
  rw [←prod_const]
  exact prod_le_prod (fun i _ => by unfold lagPrice; positivity)
    (fun i m => lagLe mono (late i (mem_inter.mp m).2))

def bits (e : Shape n) (s : Finset (Fin n)) : ℚ :=
  ∏ i ∈ s, (1:ℚ) / 2^(e.2 i).bits.length

theorem plainProduct (ht : t+11 ≤ B) (h : ∀ i ∈ s, b ≤ (e.2 i).lag) :
    (∏ i ∈ s, fee (t+11) (B+(e.2 i).lag) (e.2 i).bits) ≤
      (2^(t+22-B-b) / 2048 : ℚ)^s.card * bits e s := by
  rw [bits,←prod_const,←prod_mul_distrib]
  apply prod_le_prod (fun i _ => by unfold fee base; positivity)
  intro i m
  rw [←mul_div_assoc,mul_one]
  exact feeLe _ ht (h i m)

theorem groupPlain (ht : t+11 ≤ B) (sub : L ⊆ s) (late : Late e L) :
    (∏ i ∈ s, fee (t+11) (B+(e.2 i).lag) (e.2 i).bits) ≤
      2^((s \ L).card*(t+22-B) + L.card*(t+22-B-4)) * bits e s / 2^(11*s.card) := by
  rw [←prod_sdiff sub]
  refine (mul_le_mul (plainProduct (e:=e) ht (fun _ _ => Nat.zero_le _))
    (plainProduct ht late) (by unfold fee base; positivity) (by unfold bits; positivity)).trans_eq ?_
  have eq : bits e s = bits e (s \ L) * bits e L := (prod_sdiff sub).symm
  rw [eq,Nat.sub_zero,div_pow,div_pow,←pow_mul,←pow_mul,pow_add,
    mul_comm (s \ L).card, mul_comm L.card, pow_mul 2 11,
    show (2:ℚ)^11=2048 by norm_num,
    show (2048:ℚ)^s.card = 2048^(s \ L).card * 2048^L.card by
      rw [←pow_add,card_sdiff_add_card_eq_card sub]]
  ring

#print axioms lagProduct
#print axioms groupPlain
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
