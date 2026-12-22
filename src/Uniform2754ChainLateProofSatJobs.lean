import Uniform2754ChainLateProofSatCommon
import Uniform2754ChainLateProofSatDirectRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 360000

structure Jobs where
  bank : Bank
  tables : Bool → ℕ → Table
  address : Bool → ℕ → ℕ → ℕ → ℕ
  plans : ℕ → BatchPlan
  common : ℕ → Common

namespace Jobs
def table (J : Jobs) (g : ℕ) :=
  let r := (J.common g).rep
  J.tables r.i r.w.k

def addresses (J : Jobs) (g : ℕ) :=
  let r := (J.common g).rep
  J.address r.i r.w.k

def cost (J : Jobs) (S : Store) (u b n g j : ℕ) :=
  let p := J.plans g
  let k := (J.common g).rep.w.k
  J.bank.rawCost (J.table g) (J.addresses g) p u b n k (S.count g) j

def Group (J : Jobs) (S : Store) (u b n g : ℕ) :=
  let c := J.common g
  let p := J.plans g
  c.All p (J.table g) J.bank (J.addresses g) u b n (S.count g) ∧
    ∀ j < S.count g, c.One p u b n j (S.key g j)

def Checks (J : Jobs) (g : ℕ) (A : Deck) (V : Page) :=
  let r := (J.common g).rep
  (J.table g).Checked A r.w.k (J.plans g).top r.i V ∧
    ∀ d ≤ (J.plans g).top, J.bank.Matches (J.table g) r.w.k d (J.addresses g d)

theorem step {u b n : ℕ} {S : Store} {I Q V : Page} {A : Deck}
    {tail : Tail} {J : Jobs}
    (hb : b < 10) (hn : n ≤ 28) (hd : 0 < Packed.scale u b n 1)
    (ht : 0 < den u b * (16*radix b)) (h : Covers (unitSize n) Q V)
    (ok : J.bank.Correct V)
    (checked : ∀ g < S.groups, J.Checks g A V)
    (groups : ∀ g < S.groups, J.Group S u b n g)
    (suffix : ∀ i k, k ≤ n → ∀ c, (c = 0 ∧ S.pool i k ≠ 0) ∨ c = cut b n k →
      high u b n A Q i k c ≤ tail i k c * unitSize n)
    (test : S.Tests u b n I tail (J.cost S u b n)) :
    S.Bounded n (advance u b n A I Q) := by
  refine Store.stepOK hb hd ?_ suffix test
  intro g hg j hj
  obtain ⟨gridOK,addr⟩ := checked g hg
  obtain ⟨all,each⟩ := groups g hg
  have one := each j hj
  have fit := Common.fits hn ok addr all one
  have key := one.2.1
  have hi := (S.key g j).retain.1
  have hk := (S.key g j).retain.2
  rw [key] at hi hk
  unfold cost
  dsimp only
  rw [Bank.rawCost_eq _ _ _ _ _ _ _ _ _ _ hj ok addr gridOK,hk]
  rw [hi,hk] at gridOK
  have out := BatchPlan.bound hn ht hj gridOK h fit
  unfold BatchPlan.cost at out
  exact out

#print axioms step
end Jobs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
