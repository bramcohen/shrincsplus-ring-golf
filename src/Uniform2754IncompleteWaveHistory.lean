import Uniform2754IncompleteWaveKey
import Uniform2754IncompleteWaveNamed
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
open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)
open _root_.Uniform2754.IncompleteLaw (Spec)

variable {ι : Type}

def Stage.departed (u : Stage n) := u.owners \ u.survivors

theorem Stage.departedCard (u : Stage n) :
    u.departed.card = u.owners.card - u.survivors.card :=
  card_sdiff_of_subset (show u.survivors ⊆ u.owners from filter_subset _ _)

structure History (u : Stage n) (K V : Finset (Fin n)) (a : ℕ) (good : Bool) (m i : ℕ) : Prop where
  valid : u.Valid
  centers : u.centers = K
  fresh : u.fresh = V
  count : u.owners.card = a
  flag : u.good = good
  mask : u.M = m
  live : u.survivors.card = i

theorem Stage.eqOfFields {u w : Stage n} (x : u.x = w.x) (m : u.M = w.M)
    (g : u.good = w.good) : u = w := by
  cases u
  cases w
  simp_all

theorem historyLe (D : WordBlock) (G : Group) (T : Vec Cut ℚ≥0)
    (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r) (word : D.word = earlyTable S)
    (K V : Finset (Fin n)) (a k : ℕ) (hk : K.card = k) (hv : V.card = a-k)
    (good : Bool) (m i : ℕ) (v : Mon) (x y : ℕ)
    (A : Finset ι) (u : ι → Stage n) (p : ι → ℚ≥0)
    (hist : ∀ j ∈ A, History (u j) K V a good m i)
    (rest : ∀ C ⊆ A, ∀ w : Stage n, History w K V a good m i →
      (∀ j ∈ C, u j = w) →
      ∑ j ∈ C, p j ≤ repairMass v * x.factorial *
        ∑ R ∈ w.departed.powerset, nextMass D G T i (v.l+R.card) x y * D.ret^R.card) :
    ∑ j ∈ A, namedRun S K V (u j).x * p j ≤ limitFee D G T a k good m v x y i := by
  rcases A.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]
    exact zero_le
  have b := hist j hj
  have dis : Disjoint K V := by rw [←b.centers,←b.fresh]; exact (u j).split.2
  have hm : m < 16 := b.mask ▸ b.valid.bound
  refine transitionLe D G T S hc hr word K V dis a k hk hv good m i hm v x y A
    (fun j => (u j).x) ?_ ?_ ?_ p ?_
  · intro l hl
    have d := hist l hl
    rw [←d.centers,←d.fresh,(u l).split.1]
    exact ⟨d.valid.legal,d.valid.off⟩
  · intro l hl
    have d := hist l hl
    rw [←d.centers,←d.fresh,(u l).split.1,←d.mask]
    exact ⟨d.valid.state,d.live⟩
  · intro l hl
    have d := hist l hl
    rw [←d.fresh,←d.mask,←d.flag]
    exact d.valid.flag
  intro C sub same
  obtain ⟨l,hl,eq⟩ : ∃ l ∈ A, ∀ r ∈ C, u r = u l := by
    rcases C.eq_empty_or_nonempty with e|⟨l,hl⟩
    · exact ⟨j,hj,by simp [e]⟩
    refine ⟨l,sub hl,fun r h => ?_⟩
    exact Stage.eqOfFields (same r h l hl)
      ((hist r (sub h)).mask.trans (hist l (sub hl)).mask.symm)
      ((hist r (sub h)).flag.trans (hist l (sub hl)).flag.symm)
  have d := hist l hl
  exact ⟨(u l).departed,by rw [Stage.departedCard,d.count,d.live],rest C sub _ d eq⟩

#print axioms historyLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
