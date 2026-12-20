import Coupling
import Mathlib.Data.Vector.Basic
import Mathlib.SetTheory.Cardinal.Finite

open Coupling LocalComparison
namespace ContactCount

abbrev Bits (n : ℕ) := {s : List Bool // s.length = n}

theorem bits_card (n : ℕ) : Nat.card (Bits n) = 2^n := by
  change Nat.card (List.Vector Bool n) = _
  rw [Nat.card_congr (Equiv.vectorEquivFin Bool n), Nat.card_fun]
  simp

variable {n : ℕ}

abbrev Match (e : Bits n ≃ Bits n) (k : ℕ) (suffix : List Bool) :=
  {s : Bits n // (e s).val.drop (n-k) = suffix}

def freePrefix (e : Bits n ≃ Bits n) (k : ℕ) (h : k ≤ n)
    (suffix : List Bool) (l : suffix.length = k) :
    Match e k suffix ≃ Bits (n-k) where
  toFun s := ⟨(e s.val).val.take (n-k), by simp [(e s.val).property]⟩
  invFun u := ⟨e.symm ⟨u.val ++ suffix, by simp [u.property,l,h]⟩, by
    rw [e.apply_symm_apply]
    change (u.val ++ suffix).drop (n-k) = suffix
    simpa only [u.property] using (List.drop_left (l₁ := u.val) (l₂ := suffix))⟩
  left_inv s := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change (e s.val).val.take (n-k) ++ suffix = _
    simpa only [s.property] using (List.take_append_drop (n-k) (e s.val).val)
  right_inv u := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    simpa only [u.property] using (List.take_left (l₁ := u.val) (l₂ := suffix))

variable (t : ℕ → Bool) (z : ℕ → ℕ) (i x : ℕ)

abbrev Agree (n k : ℕ) :=
  Match (fixedEquiv (predict z) t i x n) k (segment t (i+(n-k)) k)

theorem agree_card (k : ℕ) (h : k ≤ n) :
    Nat.card (Agree t z i x n k) = 2^(n-k) :=
  (Nat.card_congr (freePrefix _ k h _ (segment_length _ _ _))).trans (bits_card _)

abbrev Meet (n : ℕ) := {s : Bits n // walk x s.val = z (i+n)}

theorem comparison (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)
    (hx : x < 2049) (hn : 11 ≤ n) :
    Nat.card (Meet z i x n) ≤ 2^(n-11) ∧
    Nat.card (Agree t z i x n 9) = 2^(n-9) ∧
    4 * Nat.card (Meet z i x n) ≤ Nat.card (Agree t z i x n 9) := by
  let f : Meet z i x n → Agree t z i x n 11 := fun s => ⟨s.val, by
    have m : walk x s.val.val = z (i+s.val.val.length) := by rw [s.val.property]; exact s.property
    have r := run t z route i x hx s.val.val m 11 le_rfl (by rw [s.val.property]; exact hn)
    rw [s.val.property] at r
    exact r⟩
  have : Finite (Bits (n-11)) := Finite.of_equiv _ (Equiv.vectorEquivFin Bool (n-11)).symm
  have : Finite (Agree t z i x n 11) :=
    Finite.of_equiv _ (freePrefix (fixedEquiv (predict z) t i x n) 11 hn _
      (segment_length t (i+(n-11)) 11)).symm
  have b := Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun u : Agree t z i x n 11 => u.val) h))
  rw [agree_card t z i x 11 hn] at b
  rw [agree_card t z i x 9 (by omega)]
  refine ⟨b,rfl,?_⟩
  rw [show n-9 = 2+(n-11) by omega,pow_add]
  exact Nat.mul_le_mul_left 4 b

/-- Independent helper words at the same fixed contact. This does not assume
independence of different contact times on one helper path. -/
theorem simultaneous (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)
    (hx : x < 2049) (hn : 11 ≤ n) (m : ℕ) :
    Nat.card (Fin m → Meet z i x n) ≤ (2^(n-11))^m ∧
    Nat.card (Fin m → Agree t z i x n 9) = (2^(n-9))^m ∧
    4^m * Nat.card (Fin m → Meet z i x n) ≤ Nat.card (Fin m → Agree t z i x n 9) := by
  obtain ⟨b,a,c⟩ := comparison t z i x route hx hn
  simp only [Nat.card_fun, Nat.card_fin]
  exact ⟨Nat.pow_le_pow_left b m,congrArg (· ^ m) a,
    by rw [← mul_pow]; exact Nat.pow_le_pow_left c m⟩

/-- Two contacts on the same path, recorded as consecutive blocks.
At the boundary the starting state of the next block is forced. -/
abbrev Twice (n d : ℕ) :=
  {w : Bits n × Bits d // walk x w.1.val = z (i+n) ∧
    walk x (w.1.val ++ w.2.val) = z (i+n+d)}

theorem separated (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)
    (hx : x < 2049) (hn : 11 ≤ n) {d : ℕ} (hd : 11 ≤ d) :
    Nat.card (Twice z i x n d) ≤ 2^(n-11) * 2^(d-11) ∧
    16 * Nat.card (Twice z i x n d) ≤
      Nat.card (Agree t z i x n 9 × Agree t z (i+n) (z (i+n)) d 9) := by
  let e : Twice z i x n d ≃ Meet z i x n × Meet z (i+n) (z (i+n)) d :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩,⟨w.val.2,by
        have b := w.property.2
        rw [Divergence.append,w.property.1] at b
        exact b⟩)
      invFun := fun w => ⟨(w.1.val,w.2.val),w.1.property,by
        simp only [Divergence.append,w.1.property]
        exact w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hz : z (i+n) < 2049 := by
    rw [show i+n = (i+n-1)+1 by omega,route]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨a,_,b⟩ := comparison t z i x route hx hn
  obtain ⟨c,_,f⟩ := comparison t z (i+n) (z (i+n)) route hz hd
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod]
  refine ⟨Nat.mul_le_mul a c,?_⟩
  rw [show 16 = 4*4 by decide, mul_mul_mul_comm]
  exact Nat.mul_le_mul b f

end ContactCount
