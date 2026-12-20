import Uniform2754IncompleteTerminalNormalize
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {w M : ℕ} {x : Fin n → Choice} {m : MaskRow s} {e : Shape n}

def wordEntry (L : Lists B k r b s) (w M : ℕ) (x : Fin n → Choice)
    (paid : Bool) (e : Shape n) : Entry n :=
  ⟨x,e,added s x paid,L.owners w (failedSlots M),M⟩

theorem paidPrior (s : Finset (Fin n)) (x : Fin n → Choice) : prior s x true = ∅ := by
  simp [prior]

theorem paidAdded (s : Finset (Fin n)) (x : Fin n → Choice) : added s x true = active s x := by
  simp [added,paidPrior]

theorem WordWitness.valid (a : WordWitness B k r b s w m x M)
    (L : Lists B k r b s) (lo : 36 ≤ B) (small : n ≤ 28)
    (eq : e.1 = readBits r B (46-B)) (cs : ∀ i ∈ s, contact k B r (b i) (e.2 i))
    (U S : Finset (Fin n)) (paid : Bool) (v : added s x paid ⊆ S)
    (h : L.owners w (failedSlots M) ⊆ S \ added s x paid) :
    (wordEntry L w M x paid e).valid B e.1 w paid (prior s x paid) S U := by
  have val := activeLegal (s:=s) (x:=x) paid (fun i hi => ⟨(a.models i hi).1,a.small i hi⟩)
  have decomp := (activeDecomp s x paid).1
  exact ⟨v,h,val,by simpa only [wordEntry,decomp] using a.off,a.bound,by simpa only [wordEntry,decomp] using a.state,
    L.wordCover lo small eq cs U a.fail⟩

theorem wordEntryNext (w M : ℕ) (x : Fin n → Choice)
    (L : Lists B k r b s) (paid : Bool) (e : Shape n) :
    (wordEntry L w M x paid e).next (prior s x paid) = liveSet (active s x) x := by
  rw [Entry.next,wordEntry]
  exact congrArg (fun t => liveSet t x) (activeDecomp s x paid).1

#print axioms WordWitness.valid
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
