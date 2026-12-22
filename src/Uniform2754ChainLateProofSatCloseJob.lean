import Uniform2754ChainLateProofSatWiring

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1600000

def Store.Pools (S : Store) (u b n : ℕ) (I : Page) (tail : Tail) :=
  let D := Packed.scale u b n 1
  ∀ i k, k ≤ n → S.pool i k ≠ 0 →
    Packed.upward ((I.pool i k+12)*D) (unitSize n) + tail i k 0 ≤ S.pool i k * D

instance (S : Store) (u b n : ℕ) (I : Page) (tail : Tail) :
    Decidable (S.Pools u b n I tail) := by unfold Store.Pools; infer_instance


theorem Jobs.close {J : Jobs} {R : Channels} {S : Store} {I Q V : Page} {A : Deck}
    {u b n : ℕ} {tail : Tail}
    (hb : b < 10) (hn : n ≤ 28) (hd : 0 < Packed.scale u b n 1)
    (ht : 0 < den u b * (16*radix b)) (h : Covers (unitSize n) Q V)
    (ok : J.bank.Correct V) (small : V.Small)
    (first : b = 0 → ∀ g < S.groups, (J.common g).rep.i = false ∧ (J.plans g).top = 0)
    (valid : ∀ i k d, LaneUsed b n i k d → R.Valid A k d i)
    (wired : ∀ i k d, LaneUsed b n i k d → J.Wired R i k d)
    (fine : J.Sweep S u b n I tail 0 S.groups)
    (suffix : ∀ i k, k ≤ n → ∀ c, (c = 0 ∧ S.pool i k ≠ 0) ∨ c = cut b n k →
      high u b n A Q i k c ≤ tail i k c * unitSize n)
    (pool : S.Pools u b n I tail) :
    S.Bounded n (advance u b n A I Q) := by
  have pass (g : ℕ) (hg : g < S.groups) := fine g (Nat.zero_le _) hg
  refine Jobs.step hb hn hd ht h ok ?_
    (fun g hg => (pass g hg).1) suffix ⟨fun g hg => (pass g hg).2,pool⟩
  exact fun g hg => checkedAt (pass g hg).1 (fun e => first e g hg) valid wired small

#print axioms Jobs.close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
