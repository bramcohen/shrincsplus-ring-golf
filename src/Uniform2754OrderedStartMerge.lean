import Uniform2754OrderedStartTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

theorem accountsSound (hs : s ≤ 36) (B : ℕ) (flags : Fin n → Bool) (i : Fin n) :
    Account.sound (initialAccounts B s flags i) :=
  validSound (readySelected (B:=B) hs (fun _ => ∅) univ flags
    (fun i _ => mem_univ i) (fun _ => false) i _ (Subset.refl _)) hs

theorem jointMerge {xs : List (Cover.Mark (Fin n))} {frame : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete frame p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool) (T K : Finset (Fin n))
    (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (dates : Account.calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card)) (hs : s ≤ 36)
    (hq : n ≤ q) (vr : Wave.valid q f) (M : Policies)
    (stable : ∀ i, Coins.stable (S i)) (inv : ∀ (b : Bonus n) t, Coins.shift b t ∈ D → t ∈ D) :
    ∃ V : Finset (Archive n),
      (∀ u ∈ V, permittedForm bs g q f M T K flags u) ∧
      wholeMean S (fun z => Contacts.Masks.ind (z.2.1 ∈ D ∧
        Account.qualifies s (j+1) q f bs T K flags z.1 z.2.1 z.2.2)) ≤
        ∑ u ∈ V, (u.rate bs * archiveCost k s j P H w xs S flags g bs T K E u) *
          markedRate bs u := by
  let Q := fun (v : DrawRanks n) t (A : Ranks ↥T) (b : Bonus n) x =>
    Coins.shift b t ∈ D ∧ Account.requests s (j+1) q f bs T K flags v t A b x
  have offer (v : DrawRanks n) (t : Tape) (A : Ranks ↥T) (b : Bonus n) (x : Fin n → Seed)
      (_ : x ∈ Fintype.piFinset S) (p : Q v t A b x) :
      Account.offered bs q f (symbols v) (play ∘ shifts b x) (goal (j+1) (Coins.shift b t)) ∧
      (∀ i, flags i = Account.live (play (shifts b x i)) (goal (j+1) (Coins.shift b t)) s) ∧
      (∀ i, i ∈ K ↔ Account.live (play (shifts b x i)) (goal (j+1) (Coins.shift b t)) 36 = true) ∧
      terminalTrial (j+1) T K (switchRanks T v A) t b.1 x b.2 := by
    obtain ⟨cover,start,key,term⟩ := p.2
    refine ⟨?_,start,key,term⟩
    intro d hd i
    have stop := Account.tiny dates d hd
    exact (cover d hd i).imp_right (Account.preserved A b (by omega)).mp
  choose U pass pay using fun v => jointTight w e hj lo hi target past reprU reprS
    flags T K v g bs E dates tbl pos hs hq vr M (Q v) (offer v) (fun t _ b _ a => inv b t a.1)
  obtain ⟨V,cover⟩ := Account.joinFinite (fun v (_ : Unit) => U v)
  have forms (u) (hu : u ∈ V) : permittedForm bs g q f M T K flags u := by
    obtain ⟨v,_,m⟩ := (cover u).mp hu
    obtain ⟨t,h⟩ := (pass v u m).1
    exact ⟨⟨v,Account.erase h⟩,(pass v u m).2⟩
  refine ⟨V,forms,?_⟩
  rw [Account.refreshed S stable (fun v t x => t ∈ D ∧
    Account.qualifies s (j+1) q f bs T K flags v t x) T]
  refine (avgMono fun v => pay v).trans (Account.scored dates U V
    (fun u => u.rate bs * archiveCost k s j P H w xs S flags g bs T K E u) ?_ ?_ ?_ ?_)
  · exact fun v u hu => (cover u).mpr ⟨v,(),hu⟩
  · exact fun u hu => mul_nonneg (forms u hu).2.1
      (mul_nonneg (jointRateNN ..) (Seeds.priceNN (s:=s) (u:=u) (g:=g) (bs:=bs) (T:=T) (K:=K) S (accountsSound hs (j+1) flags) pos))
  · intro u hu d hd
    obtain ⟨v,h⟩ := (forms u hu).1
    rw [h.1,fullMask,if_neg hd]
  intro v u hu
  obtain ⟨t,h⟩ := (pass v u hu).1
  exact (Account.erase h).1

#print axioms Seeds.jointMerge
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
