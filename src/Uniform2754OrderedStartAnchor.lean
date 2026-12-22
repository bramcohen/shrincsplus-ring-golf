import Uniform2754OrderedStartJointAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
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

def receipt (B s g : ℕ) (S : Fin n → Finset Seed) (flags : Fin n → Bool)
    (bs : List ℕ) (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (u : Archive n) :=
  avg (fun A => renewCount B (u.slice B t s g
    (selected B s S (occupied (u.initial g bs T K)) flags t) (initialAccounts B s flags) bs)
      T K (switchRanks T v A) t)

theorem paidAt (h : B ≤ 44) (dates : Account.calendar s bs) (hq : n ≤ q) (vr : Wave.valid q f)
    (Q : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x, x ∈ Fintype.piFinset S → Q A b x →
      Account.offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i, flags i = Account.live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i, i ∈ K ↔ Account.live (play (shifts b x i)) (goal B (Coins.shift b t)) 36 = true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies) :
    ∃ U : Finset (Archive n),
      (∀ u ∈ U, u.permitted bs g q f M T K R B t ∧ 0 ≤ u.rate bs ∧
        Account.compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i, u.initial g bs T K i = .centered ↔ flags i = true) ∧
        ∃ x, u.admits B t s g (initialAccounts B s flags) bs T K x) ∧
      avg (fun A => avg (fun b => ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind (Q A b x))) ≤
        ∑ u ∈ U, u.rate bs * receipt B s g S flags bs T K v t u := by
  let c := initialAccounts B s flags
  have hot (i) : (c i).hot = flags i := siteAccount_hot ..
  let cond := fun j : Account.Trial T => j.2.2 ∈ Fintype.piFinset S ∧ Q j.1 j.2.1 j.2.2
  let test := fun (j : Account.Trial T) (u : Archive n) =>
    u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) ∧ u.admits B t s g c bs T K j.2.2
  have pay (j : Account.Trial T) (k : cond j) : Pays (test j) (Archive.rate bs) := by
    obtain ⟨e,l,r,_⟩ := event j.1 j.2.1 j.2.2 k.1 k.2
    exact Account.draw h dates hq vr e (fun i => (hot i).trans (l i)) r T g M
  obtain ⟨U,ok,meet⟩ := Account.unite cond test _ pay
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨⟨j,_,p,w⟩,nn⟩ := ok u hu
    exact ⟨⟨j.2.1,j.2.2,p⟩,nn,w.2.2,by simpa only [hot] using Account.anchor w,_,w⟩
  refine Account.byMean (B:=B) S U T K v t Q (fun u => u.slice B t s g
    (selected B s S (occupied (u.initial g bs T K)) flags t) c bs)
    (Archive.rate bs) (fun u hu => (ok u hu).2) ?_
  intro A b x hx yes
  obtain ⟨W,faces,total⟩ := meet (A,b,x) ⟨hx,yes⟩
  refine ⟨W,?_,total⟩
  intro u hu
  obtain ⟨⟨inside,_,adm⟩,nn⟩ := faces u hu
  refine ⟨⟨inside,Account.included adm ?_,(event A b x hx yes).2.2.2⟩,nn⟩
  rw [guardEq]
  refine mem_filter.mpr ⟨hx,fun i _ => ?_⟩
  have hs : s ≤ 44 := by cases bs <;> simp only [Account.calendar] at dates <;> omega
  have same := CarrierTapePaid.live_congr ((Coins.sameSeed (x i) (Coins.fstBits (b.2 i))).1 s hs)
    ((Coins.sameGoal (B:=B) t (Coins.fstBits b.1) h).1 s hs)
  exact same.symm.trans ((event A b x hx yes).2.1 i).symm

#print axioms Seeds.paidAt
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
