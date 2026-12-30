import Uniform2752LargeSweepFibers

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section

variable {q : ℕ}

def following (c : Tests q) (a : Bucket q) (r : Ticket) (b : Fin 11) : ℕ :=
  if b.val = 0 then (hits (c.second r) a).card
  else (hits (c.center r ⟨b.val - 1,by omega⟩) a).card

theorem following_lt {c : Tests q} {a : Bucket q} {r : Ticket}
    (h : sweepAllowed c a r) (b : Fin 11) : following c a r b < 30 := by
  unfold following
  split
  · exact lt_of_lt_of_le (lt_of_not_ge fun z => h (.inr (.inl z))) (by decide : 16 ≤ 30)
  · rename_i hn
    have t : (hits (c.center r ⟨b.val - 1,by omega⟩) a).card < 13 :=
      lt_of_not_ge fun z => h (.inr (.inr (.inl ⟨_,z⟩)))
    exact t.trans_le (by decide)

/-- Off the retained event this code is arbitrary. Every retained count
fits in Fin 30. The last two blocks have no exit test. -/
def encode (k : Fin 3) (a : Bucket q) (r : Ticket) : History :=
  let c := MiddleBand.physical k q
  (Fin.ofNat 30 (hits (c.first r) a).card,fun b =>
    (Fin.ofNat 30 (following c a r b),
      if hb : b.val < 9 then
        let i : Fin 9 := ⟨b.val,hb⟩
        Fin.ofNat 30 (MiddleBand.adjusted k a r i (MiddleBand.survivors k a r i))
      else 0))

theorem encode_exact (k : Fin 3) (a : Bucket q) (r : Ticket)
    (h : sweepAllowed (MiddleBand.physical k q) a r) :
    (encode k a r).1.val = (hits ((MiddleBand.physical k q).first r) a).card ∧
    (∀ b, ((encode k a r).2 b).1.val = following (MiddleBand.physical k q) a r b) ∧
    (∀ i : Fin 9, ((encode k a r).2 ⟨i.val,by omega⟩).2.val =
      MiddleBand.adjusted k a r i (MiddleBand.survivors k a r i)) ∧
    (∀ b : Fin 11, 9 ≤ b.val → ((encode k a r).2 b).2.val = 0) := by
  refine ⟨Nat.mod_eq_of_lt (lt_of_not_ge fun z => h (.inl z)),
    fun b => Nat.mod_eq_of_lt (following_lt h b),?_,?_⟩
  · intro i
    have ht : MiddleBand.adjusted k a r i (MiddleBand.survivors k a r i) ≤ 29 :=
      adjusted_bound k a r true h i _
    simp only [encode,dif_pos i.isLt]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)
  · intro b hb
    simp [encode,not_lt.mpr hb]

#print axioms encode_exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
