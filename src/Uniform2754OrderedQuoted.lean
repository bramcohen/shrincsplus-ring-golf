import Uniform2754OrderedPlainGroup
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}



def Quoted (s : ℕ) (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) (R : ℚ) :=
  ∃ (bs : List ℕ) (g q f : ℕ) (M : Policies) (E : ℕ → ℕ → ℚ) (F : ℕ → Lanes n → ℚ)
      (A : Finset (Lanes n)),
    calendar s bs ∧ (∀ i l,0 ≤ ρ i l) ∧
    (∀ z,0 ≤ F 36 z) ∧ (∀ t : Teams n,t.cost E ≤ F 36 t.final) ∧
    recurring g q f M F bs ∧ (∀ a : Lanes n,a∈A ↔ liveLanes a∈selectedFlags accept) ∧
    n ≤ q ∧ Wave.valid q f ∧ (∀ j : Teams n,0 ≤ j.cost table8) ∧
    (∀ j : Teams n,j.cost table8 ≤ j.cost E) ∧ s<36 ∧
    (∑ a∈A,firstCost ρ a * F s a) ≤ R

variable {accept : Fin n → Bool → Prop} {ρ : Fin n → Lane → ℚ} {bill R : ℚ}

theorem Quoted.plain (h : Quoted s accept ρ R) (i : Fin n)
    (cert : PlainCertificate w s accept ρ bill) : bill ≤ R := by
  obtain ⟨bs,g,q,f,M,E,F,A,dates,good,low,atEnd,recur,covers,hq,vr,nn,cap,early,limit⟩ := h
  obtain ⟨U,st,flags,fees,price⟩ := cert
  exact price.trans ((plainPrice (B:=0) (t:=tapeOf w) (selectedFlags accept) dates ρ good
    low atEnd recur A covers i (by decide) hq vr nn cap early st flags fees).trans limit)

theorem Quoted.departures (h : Quoted s accept ρ R) (i : Fin n)
    (hg : G ≤ 8) (center : ∀ b,accept i b → b=true) (credit : 1 ≤ ρ i .centered)
    (cost : ℕ → ℚ)
    (cert : ∀ d ≤ G,∃ t S,FlagDeparture 0 s G d (selectedFlags accept) i ρ (cost d) t S) :
    (∑ d ∈ range (G+1),cost d / 2^min G (d+1)) ≤ R := by
  obtain ⟨bs,g,q,f,M,E,F,A,dates,good,low,atEnd,recur,covers,hq,vr,nn,cap,early,limit⟩ := h
  exact (flagDepartures (selectedFlags accept) dates ρ good low atEnd recur A covers i G
    (by decide) hg hq vr nn cap early (fun H hH => center _ ((mem_filter.mp hH).2 i))
    credit cost cert).trans limit
#print axioms Quoted.plain
#print axioms Quoted.departures
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
