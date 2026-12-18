import Uniform2754ChainRepairTerminal
import Uniform2754ChainRepairChart
import Uniform2754ChainRepairCanonical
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


structure Anchor (n : ℕ) (k : Fin 3) (B : ℕ) where
  good : Ticket → Bucket n → Finset (Fin n) → Prop
  existsGood : ∀ x b,Event.regular k b x → ∃ S,S.Nonempty ∧ good x b S
  seen : ∀ x b S,good x b S → ∀ i∈S,visible B (Event.path k x) (Event.path k (b i))

def on36 (n : ℕ) (k : Fin 3) : Anchor n k 36 :=
  ⟨Plan.pinned36 k,fun _ _ h => Plan.anchor h,fun _ _ _ h => Plan.captured h le_rfl⟩

def landing (o : Anchor n k B) (U : Finset (Fin n)) (v : DrawRanks n) (e : Shape n) :=
  ∃ (x : Ticket) (b : Bucket n),o.good x b U ∧
    sameLate (B/4) x.2 v.1 ∧ e.1=readBits x B (46-B) ∧
    (∀ i∈U,sameLate (B/4) (b i).2 (v.2 i) ∧ firstContact k B x (b i) (e.2 i)) ∧
    ∀ i∉U,e.2 i=⟨0,0,[]⟩

def landingCeiling (o : Anchor n k B) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Finset (Shape n),
  (∀ v,∀ e∈W v,landing o U v e) →
  avg (fun v => ∑ e∈W v,Plan.cost U e) ≤ C U.card * U.card.factorial

namespace Plan
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs) (o : Anchor n k B)

def anchoredSite (s : Finset Spot) (x : Ticket) (b : Bucket n)
    (c : Chart n k (j+1) (j+12) B) :=
  ((∀ u,u≤B → c.row d.frame d.w.width u x b) ∧
    ∃ (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth)
      (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n)
      (e : d.paid B x b S v a), o.good x b S ∧ c=d.makePaid l sub e) ∧
      ∀ i∈c.S,firstContact k B x (b i) (c.v i)

theorem sitePrint (s : Finset Spot) (x : Ticket) (b : Bucket n)
    (u : d.applied s B x b) : ∃ c,d.anchoredSite o s x b c := by
  obtain ⟨reg,a,hist⟩ := d.serveFull u.2.2
  obtain ⟨S,ne,m⟩ := o.existsGood x b reg
  have pick (i : Fin n) : ∃ w,i∈S → firstContact k B x (b i) w := by
    by_cases h : i∈S
    · obtain ⟨_,c⟩ := read u.1 (o.seen x b S m i h)
      obtain ⟨w,g⟩ := chooseFirst c
      exact ⟨w,fun _ => g⟩
    exact ⟨⟨0,0,[]⟩,fun p => False.elim (h p)⟩
  choose w g using pick
  have t : d.paid B x b S w a := ⟨ne,reg,fun i h => (g i h).1,hist⟩
  refine ⟨d.makePaid u.1 u.2.1 t,⟨fun _ stop => d.emittedPaid u.1 u.2.1 t u.2.2 stop,
    u.1,u.2.1,S,w,a,t,m,rfl⟩,?_⟩
  intro i h
  change i∈S at h
  simpa only [makePaid,if_pos h] using g i h

def fixedBook (s : Finset Spot) :=
  (BatchPlan.compact (d.applied s B) (d.anchoredSite o s) (d.sitePrint o s)).choose

theorem listedSite (c : Chart n k (j+1) (j+12) B) (h : c ∈ d.fixedBook o s) :
    ∃ x b,d.applied s B x b ∧ d.anchoredSite o s x b c :=
  (BatchPlan.compact (d.applied s B) (d.anchoredSite o s) (d.sitePrint o s)).choose_spec.2 c h
#print axioms listedSite
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

