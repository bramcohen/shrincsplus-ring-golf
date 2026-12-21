import Uniform2754HighLoadCarrierFits
import Uniform2754OrderedContinuing
import Alias29PinEndWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {origin : Site} {a a' w' : Contacts.Path}

structure Aligned (origin : Site) (B s : ℕ) (a a' : Contacts.Path) : Prop where
  site : a'.site s = AnyCut.normal origin B s (a.site s)
  bits : ∀ i,s ≤ i → i<44 → a'.dir i=a.dir i

theorem Aligned.advance (lo : B ≤ s) (eq : Aligned origin B s a a')
    (low : s ≤ i) (high : i ≤ 44) : a'.site i=AnyCut.normal origin B i (a.site i) := by
  induction i,low using Nat.le_induction with
  | base => exact eq.site
  | succ i low ih =>
    rw [Path.follows,Path.follows,ih (by omega),eq.bits i low (by omega),normalStep origin (by omega)]

theorem Aligned.complete (lo : B ≤ s) (before : s ≤ 44) (eq : Aligned origin B s a a')
    (c : Aux) (i : ℕ) (low : s ≤ i) (high : i<46) :
    copies (completePath a c) (completePath a' c) origin B i := by
  have pos (j : ℕ) (l : s ≤ j) (h : j ≤ 44) :
      (completePath a' c).site j=AnyCut.normal origin B j ((completePath a c).site j) := by
    rw [unchangedSite _ _ h,unchangedSite _ _ h,eq.advance lo l h]
  by_cases small : i≤44
  · refine ⟨pos i low small,?_⟩
    rcases small.eq_or_lt with rfl|lt
    · rfl
    simpa only [completePath,if_pos lt] using eq.bits i low lt
  have is45 : i=45 := by omega
  subst i
  refine ⟨?_,rfl⟩
  rw [show 45=44+1 by rfl,(completePath a' c).follows 44,(completePath a c).follows 44,pos 44 (by omega) le_rfl,
    normalStep origin (by omega)]
  rfl

theorem alignedSupply (lo : B ≤ s) (hi : s ≤ 44) (eq : Aligned origin B s a a')
    (target : Aligned origin B s w w') (c b : Aux) (d : Fin 4) :
    Contacts.Masks.supplies (realize (a'.site 44) c) (realize (w'.site 44) b) d ↔
      Contacts.Masks.supplies (realize (a.site 44) c) (realize (w.site 44) b) d := by
  rw [←endAsRealized,←endAsRealized,←endAsRealized,←endAsRealized]
  have goal44 := target.complete lo hi b 44 hi (by decide)
  exact endMatch (lo.trans hi) (eq.complete lo hi c 45 (by omega) (by decide)) goal44
    (target.complete lo hi b 45 (by omega) (by decide))
    ((eq.complete lo hi c 44 hi (by decide)).event (lo.trans hi) goal44) _ _ d
#print axioms alignedSupply
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {origin : Site} {a a' w' : Contacts.Path}

theorem validAt {I : Type} (w : Contacts.Path) (a : I → Contacts.Path) (R : Ranks I) (t : ℕ) :
    (Joined (paths a) (45-t) (t+1) (Sibling w t) ∨ covered w a R t) ↔
      Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t := by
  constructor
  · rintro (seen|hit|send)
    · exact Or.inl seen
    · exact Or.inl (visitedJoined _ _ _ _ hit)
    exact Or.inr send
  rintro (seen|send)
  · exact Or.inl seen
  exact Or.inr (Or.inr send)

theorem alignedCheck (lo : B ≤ s) (hi : s ≤ 44)
    (eq : ∀ k,Aligned origin B s (P k) (A k)) (target : Aligned origin B s w W)
    (c : Fin n → Aux) (b : Aux) :
    checkFrom s W A R b c ↔ checkFrom s w P R b c := by
  unfold checkFrom
  dsimp only
  refine and_congr ?_ ?_
  · refine forall_congr' fun t => forall_congr' fun low => forall_congr' fun high => ?_
    rw [validAt,validAt]
    exact CarrierValid.valid_copies (lo.trans low) (by omega)
      (fun k i li lt => (eq k).complete lo hi (c k) i (low.trans li) lt)
      (target.complete lo hi b t low (by omega))
  rw [Contacts.Masks.splitGuard,Contacts.Masks.splitGuard]
  exact forall_congr' fun d => exists_congr fun k => alignedSupply lo hi (eq k) target (c k) b d

theorem alignedFuture (lo : B ≤ s) (hi : s ≤ 44)
    (eq : ∀ k,Aligned origin B s (P k) (A k)) (target : Aligned origin B s w W) :
    Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s W A = Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w P := by
  funext R
  unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future
  simp only [alignedCheck lo hi eq target]
#print axioms alignedFuture
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

variable {I J X : Type}

def indexRanks (e : I ≃ J) : Ranks I ≃ Ranks J where
  toFun a := (fun i j => a.1 i (e.symm j),a.2)
  invFun a := (fun i j => a.1 i (e j),a.2)
  left_inv a := by simp
  right_inv a := by simp

def indexValues (e : I ≃ J) (X : Type) : (I → X) ≃ (J → X) where
  toFun a j := a (e.symm j)
  invFun a i := a (e i)
  left_inv a := by simp
  right_inv a := by simp

theorem checkSubset (e : I → J) (P : J → Contacts.Path) (R : Ranks J)
    (c : Aux) (d : J → Aux)
    (check : checkFrom s w (P ∘ e) (fun t i => R.1 t (e i),R.2) c (d ∘ e)) :
    checkFrom s w P R c d := by
  constructor
  · intro t lo hi
    rw [validAt]
    have h := check.1 t lo hi
    rw [validAt] at h
    exact CarrierValid.valid_sub e h
  rw [Contacts.Masks.splitGuard]
  intro j
  obtain ⟨i,hit⟩ := (Contacts.Masks.splitGuard _ _).mp check.2 j
  exact ⟨e i,hit⟩

theorem indexFuture [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (P : J → Contacts.Path) (w : Contacts.Path) (s : ℕ) :
    avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (P ∘ e)) ≤ avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w P) := by
  rw [avgCongr (indexRanks e)]
  apply avgMono
  intro R
  unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future
  rw [avgCongr (indexValues e Aux)]
  refine avgMono fun d => avgMono fun c => ?_
  exact Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.indicMono
    (checkSubset e P R c d)
#print axioms indexFuture
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
