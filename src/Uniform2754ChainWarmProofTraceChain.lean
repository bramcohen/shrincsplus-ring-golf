import Uniform2754ChainWarmProofTraceFlow
import Uniform2754ChainWarmProofTraceAgeLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Token (large)
open Machine (State)
open Limit (totals limitedPrice)

def keys (q cap : ℕ) : Finset Key :=
  (range (min q cap+1)).biUnion fun l =>
  (range (q-l+1)).biUnion fun i =>
  (range (q-l-i+1)).biUnion fun g =>
  (range (min i 1+1)).biUnion fun F =>
  (range (min g 1+1)).image fun G => (⟨l,0,0,i,g,F,G⟩ : Key)

theorem keyMem (q cap : ℕ) (b : Key) : b ∈ keys q cap ↔ Sized q cap b := by
  simp only [keys,mem_biUnion,mem_image,mem_range]
  constructor
  · rintro ⟨l,hl,i,hi,g,hg,F,hF,G,hG,rfl⟩
    constructor
    · simp [bucket]
    all_goals dsimp only;omega
  intro h
  obtain ⟨a,c,d,e,f⟩ := h
  have eq : (⟨b.live,0,0,b.one,b.two,b.markOne,b.markTwo⟩ : Key)=b := by
    rcases b with ⟨l,n,t,i,j,F,G⟩
    simp only [bucket,Key.mk.injEq] at a
    obtain ⟨_,rfl,rfl,_⟩ := a
    rfl
  exact ⟨b.live,by omega,b.one,by omega,b.two,by omega,b.markOne,by omega,b.markTwo,by omega,eq⟩

def values (R : WarmCore.Intake.Bank) (b : Key) := R b.live b.one b.two b.markOne b.markTwo

theorem advanceBound {q u cap k p d : ℕ} (hd : 0 < d)
    (hq : q ≤ 28) (hh : denom u (index p) + numer u (index p) ≤ 4096)
    (ha : 0 < denom u (index p)) (S : State) (valid : S.valid q)
    (W : Marked → ℕ) (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ W s)
    (old total : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j)
    (ht : ∀ j ≤ q,totals S.retained S.fineWeight j ≤ total j)
    (fit : ∀ y,young y=y → Sound y q → cover u q p W y 1 < large)
    (D A B : WarmCore.Cube) (R : WarmCore.Intake.Bank) (K : PolicyRow)
    (fits : ∀ l ≤ min q cap,Fits (D l) (A l) (B l) l)
    (ok : ∀ l ≤ min q cap,∀ i ≤ q-l,∀ g ≤ q-l-i,∀ F ≤ min i 1,∀ G ≤ min g 1,
      WarmCore.Intake.row
        (WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)))
        A B R l i g F G = true) :
    let r := values R
    let V := Fallback.fromBook D
    let T := Limit.advance cap V (2^500) u q k p d K S
    (∀ s ∈ T.retained,T.fineWeight s ≤ Paid K p r s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted (keys q cap)) issue (readRate r) j +
      up (projected q k (charges V) old j) (2^500) 1 +
      up (projected q k (limitedPrice cap V) total j) (2^500) 1 := by
  intro r V T
  refine step (cap:=cap) (k:=k) hd hq hh S valid W hw old total ho ht fit _ rfl D A B r K
    (keys q cap) (fun _ _ h _ => (keyMem _ _ _).mpr h) ?_ ?_
  · intro b h
    have a := (keyMem _ _ _).mp h
    have c := a.total
    have e := a.active
    exact fits _ (by omega)
  intro b h
  have a := (keyMem _ _ _).mp h
  have c := a.total
  have e := a.active
  apply checkEntry q cap b a W u p d hd ha A B r
  exact ok b.live (by omega) b.one (by omega) b.two (by omega) b.markOne a.one b.markTwo a.two
end Inverse
end Direct
end RoundedRates
end Forward
end

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open Machine (State)
open Limit (totals limitedPrice)
open WarmCore.Token (large)
open WarmCore.Intake (Occupancy Bank foldAge)
set_option maxHeartbeats 1500000

def weight (W : Occupancy) (s : Marked) :=
  W s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three

def priceOf (R : Bank) (s : Marked) :=
  WarmCore.Intake.read R s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three

def guards (q a b : ℕ) (W : Occupancy) (A : WarmCore.Cube) :=
  (List.range (q+1)).all fun l =>
    (List.range (q-l+1)).all fun i =>
      (List.range (q-l-i+1)).all fun g =>
        (List.range (min i 1+1)).all fun F =>
          (List.range (min g 1+1)).all fun G =>
            decide (foldAge W q a b 1 l i g F G < large) &&
            (decide (9 < l) ||
              WarmCore.Intake.Flow.enough (WarmCore.Intake.Flow.sample W q a b) A l i g F G)

def rows (q a b : ℕ) (W : Occupancy) (B : WarmCore.Cube) :=
  WarmCore.Intake.Flow.price (WarmCore.Intake.Flow.sample W q a b) B

theorem clock (R : Bank) (p cut : ℕ) (K : PolicyRow)
    (hk : ∀ s,K p s = true → cut ≤ priceOf R s) (s : Marked) :
    Paid K p (values R) s ≤ weight (WarmCore.Intake.Flow.trim cut R) s := by
  unfold Paid
  split
  · next h =>
      have he := hk s h
      unfold priceOf at he
      unfold weight WarmCore.Intake.Flow.trim
      rw [if_neg (Nat.not_lt.mpr he)]
      exact (readEq (values R) s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three).symm.le
  · exact Nat.zero_le _

theorem chain {q u k p d cut : ℕ} (hd : 0 < d)
    (hq : q ≤ 28) (hh : denom u (index p) + numer u (index p) ≤ 4096)
    (ha : 0 < denom u (index p)) (S : State) (valid : S.valid q)
    (W : Occupancy) (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight W s)
    (old total : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j)
    (ht : ∀ j ≤ q,totals S.retained S.fineWeight j ≤ total j)
    (D A B : WarmCore.Cube) (K : PolicyRow)
    (fits : ∀ l ≤ min q 9,Fits (D l) (A l) (B l) l)
    (ok : guards q (denom u (index p)) (numer u (index p)) W A = true)
    (hk : ∀ s,K p s = true →
      cut ≤ priceOf (rows q (denom u (index p)) (numer u (index p)) W B) s) :
    let R := rows q (denom u (index p)) (numer u (index p)) W B
    let r := values R
    let V := Fallback.fromBook D
    let T := Limit.advance 9 V (2^500) u q k p d K S
    (∀ s ∈ T.retained,T.fineWeight s ≤ weight (WarmCore.Intake.Flow.trim cut R) s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted (keys q 9)) issue (readRate r) j +
      up (projected q k (charges V) old j) (2^500) 1 +
      up (projected q k (limitedPrice 9 V) total j) (2^500) 1 := by
  intro R r V T
  simp only [guards,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at ok
  have hf : ∀ y,young y=y → Sound y q → cover u q p (weight W) y 1 < large := by
    intro y e h
    rw [←e]
    unfold young
    rw [packedAge]
    simp only [Sound,Counts.size] at h
    exact (ok y.base.lit (by omega) y.base.one (by omega) y.base.two (by omega)
      y.one (by omega) y.two (by omega)).1
  have bound := advanceBound (cap:=9) (k:=k) hd hq hh ha S valid (weight W) hw old total ho ht
    hf D A B R K fits
  have h := bound (by
    intro l hl i hi g hg F hF G hG
    have e := (ok l (by omega) i (by omega) g (by omega) F (by omega) G (by omega)).2
    have t := WarmCore.Intake.Flow.paid _ _ B _ _ _ _ _ (e.resolve_left (by omega))
    rw [WarmCore.Intake.Flow.sample_eq] at t
    unfold R rows
    rw [WarmCore.Intake.Flow.sample_eq]
    exact t)
  exact ⟨fun s hs => (h.1 s hs).trans (clock R p cut K hk s),h.2⟩
end Inverse
end Direct
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
