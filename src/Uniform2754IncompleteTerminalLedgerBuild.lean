import Uniform2754IncompleteTerminalAverageSum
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
variable {M N : ℕ} {x y : Fin n → Choice} {m l : MaskRow s} {e : Shape n}

def from36 (L : Lists 36 k r b s) (x y : Fin n → Choice) (M N : ℕ) (e : Shape n) : Ledger n :=
  ⟨(wordEntry L 36 M x true e).trim,prior s y false,(wordEntry L 40 N y false e).trim⟩

def from40 (L : Lists 40 k r b s) (y : Fin n → Choice) (N : ℕ) (e : Shape n) : Ledger n :=
  ⟨blankEntry n,prior s y false,(wordEntry L 40 N y false e).trim⟩

theorem guardOK {c : Ledger n} (lo : 36 ≤ B) (ok : needed B k r b s)
    (surv : c.survivors = survivor k r b s)
    (freshEq : c.freshSet B s = newcomer k r b s) : c.GuardOK B s := by
  obtain ⟨t,_,small,_⟩ := chooseGuard lo ok
  constructor
  · rw [surv,freshEq]
    exact disjoint_left.mpr fun i hi hx =>
      (mem_filter.mp hx).2.2 (mem_filter.mp hi).2
  · rw [freshEq]
    omega
  rw [surv,freshEq]
  exact union_subset (filter_subset ..) (filter_subset ..)

theorem build36 (L : Lists 36 k r b s) (small : n ≤ 28) (ok : needed 36 k r b s)
    (eq : e.1 = readBits r 36 (46-36)) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (U : Finset (Fin n)) :
    let c := from36 L x y M N e
    c.Valid 36 e.1 s U ∧ c.GuardOK 36 s ∧ c.matchFirst 36 m ∧ c.matchLast l ∧
    c.survivors = survivor k r b s ∧ c.freshSet 36 s = newcomer k r b s := by
  intro c
  obtain ⟨p,h,q,f,z⟩ := physical36 L small ok eq cs a d U
  rw [h] at q z
  refine ⟨⟨fun _ => ⟨Entry.validTrim p,Entry.trimmed _,h.symm⟩,fun bad => (by contradiction),
    Entry.validTrim q,Entry.trimmed _⟩,guardOK (c:=c) le_rfl ok z f,?_,?_,z,f⟩
  · intro _
    change aligned (added s x true) x m
    rw [paidAdded]
    exact a.align
  change aligned (prior s y false ∪ added s y false) y l
  rw [(activeDecomp s y false).1]
  exact d.align

#print axioms build36

theorem build40 (L : Lists 40 k r b s) (small : n ≤ 28) (ok : needed 40 k r b s)
    (eq : e.1 = readBits r 40 (46-40)) (cs : ∀ i ∈ s, contact k 40 r (b i) (e.2 i))
    (d : WordWitness 40 k r b s 40 l y N) (U : Finset (Fin n)) (m : MaskRow s) :
    let c := from40 L y N e
    c.Valid 40 e.1 s U ∧ c.GuardOK 40 s ∧ c.matchFirst 40 m ∧ c.matchLast l ∧
    c.survivors = survivor k r b s ∧ c.freshSet 40 s = newcomer k r b s := by
  intro c
  obtain ⟨p,q,f,z⟩ := physical40 L small ok eq cs d U
  refine ⟨⟨fun bad => by contradiction,fun _ => ⟨rfl,p⟩,Entry.validTrim q,Entry.trimmed _⟩,
    guardOK (c:=c) (by decide) ok z f,fun bad => by contradiction,?_,z,f⟩
  change aligned (prior s y false ∪ added s y false) y l
  rw [(activeDecomp s y false).1]
  exact d.align

#print axioms build40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
