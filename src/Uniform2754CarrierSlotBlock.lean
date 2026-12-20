import Uniform2754CarrierSlotTicks

/-! Sum over the possible split of one group. A recursive suffix is
shared by all return counts, including the unique empty split. -/
namespace Uniform2754.CarrierSlot
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000

def block (r : Rate) (t : Ticks) (m a : ℕ) (P : ℕ[X]) : ℕ[X] :=
  ∑ y ∈ range (m+1), C (a * ticks t m y) * X ^ partPos (splitPart r m y) * P

theorem block_le {α β : Type} {v : Readout α} {u : Readout β}
    {xs : List α} {P : ℕ[X]} (env : Envelope v xs P)
    (f : Part → α → β) {r : Rate} {t : Ticks} {m a : ℕ}
    (plain : r.plain = (t.plain : ℚ)) (used : r.used * 512 = (t.used : ℚ))
    (deg : ∀ p x, u.degree (f p x) = partPos p + v.degree x)
    (pay : ∀ p, p ∈ choices r m → ∀ x ∈ xs,
      u.weight (f p x) ≤ (a : ℚ) * ((m.factorial : ℚ) * partUnits p) * v.weight x) :
    Envelope u ((choices r m).flatMap fun p => xs.map (f p)) (block r t m a P) := by
  rw [choices,List.flatMap_map,block]
  apply ranges
  intro y hy
  apply env.prefix (f (splitPart r m y)) _ _ (fun x _ => deg _ x)
  intro x hx
  have le := Nat.le_of_lt_succ hy
  rw [Nat.cast_mul,← tick_eq plain used le]
  exact pay _ (List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩) x hx

def tailView (l : ℕ) : Readout Tail :=
  ⟨fun y => degree y.parts,fun y => (base : ℚ)^l * y.ticket * units y.parts⟩

theorem ticket_block {u : Rule} {t : ℕ → Ticks} (matchRate : Matches u t)
    (ok : u.valid) (b l g k : ℕ) (posG : 0 < g) (lo : k < u.cut) {P : ℕ[X]}
    (env : Envelope (tailView l) (packets u b l (g-u.capacity k)) P) :
    Envelope (tailView (l+1)) ((choices (u.rate k) 1).flatMap fun p =>
        (packets u b l (g-u.capacity k)).map (addTicket u g k p))
      (block (u.rate k) (t k) 1 (fraction (u.capacity k) g) P) := by
  refine block_le env _ (matchRate k lo).1 (matchRate k lo).2
    (fun p x => degree_cons p x.parts) ?_
  intro p hp x hx
  obtain ⟨tk,pr⟩ := packet_nn ok _ _ _ _ hx
  have a := choice_nn ok hp
  have nn : 0 ≤ partUnits p * (tailView l).weight x := by
    simp only [tailView,partUnits,units]
    positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (fraction_le (u.capacity k) g posG) nn).trans_eq ?_)
  · simp only [tailView,addTicket,units_cons,pow_succ]
    ring
  · simp only [Nat.factorial_one,Nat.cast_one,one_mul,mul_assoc]

#print axioms ticket_block
end
end Uniform2754.CarrierSlot
