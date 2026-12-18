import Uniform2754ChainRepairCoins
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

namespace Coins
variable {ys zs : List Bool} {a : Tape} {U : Finset (Fin n)} {e : Plan.Key n}
    {v : DrawRanks n} {q z : ℕ} {r : Draw n}

theorem forced (h : exposes ys a ≠ 0) (i : ℕ) (m : i<ys.reverse.length) (t : i<46) :
    ys.reverse[i] = a ⟨i,t⟩ := by
  have g : i<ys.length := by simpa using m
  by_contra u
  apply h
  unfold exposes
  refine prod_eq_zero (mem_univ (⟨i,t⟩ : Fin 46)) ?_
  change (if i < ys.length then Masks.ind (a ⟨i,t⟩ = ys.reverse[i]?.getD false) else 1) = 0
  rw [if_pos g,List.getElem?_eq_getElem m,Option.getD_some,Masks.ind,if_neg (Ne.symm u)]

theorem same (h : exposes ys a ≠ 0) (m : exposes zs a ≠ 0)
    (eq : ys.length=zs.length) (l : ys.length≤46) : ys=zs := by
  suffices ys.reverse=zs.reverse from by simpa using congrArg List.reverse this
  refine List.ext_getElem (by simp [eq]) ?_
  intro i j k
  have t : i<46 := lt_of_lt_of_le (by simpa using j : i<ys.length) l
  exact (forced h i j t).trans (forced m i k t).symm

theorem length (h : Plan.realizedRow q z B k U v e) :
    e.2.1.1.length=46-B ∧
    ∀ i∈U,B+(e.2.1.2 i).lag+(e.2.1.2 i).bits.length=46 := by
  obtain ⟨x,b,_,_,_,_,_,_,_,u,t,_⟩ := h
  exact ⟨by rw [u];exact (readBitsOk _ _ _).1,fun i hi => (t i hi).2.1.2.1.2.1⟩

def address (e : Plan.Key n) :=
  (e.1,fun i => ((e.2.1.2 i).lag,(e.2.1.2 i).offset))

theorem seen {s : Shape n} (h : score U s r ≠ 0) :
    exposes s.1 r.1≠0 ∧ ∀ i∈U, exposes (s.2 i).bits (r.2 i)≠0 := by
  refine ⟨left_ne_zero_of_mul h,?_⟩
  intro i hi u
  apply right_ne_zero_of_mul h
  refine prod_eq_zero (mem_univ i) ?_
  simp only [if_pos hi,u]

theorem noDouble {W : Finset (Plan.Key n)} (valid : ∀ e∈W, Plan.realizedRow q z B k U v e)
    (uniq : Set.InjOn Plan.keyID (W : Set (Plan.Key n))) (r : Draw n) :
    Set.InjOn address ({e | e∈W ∧ score U e.2.1 r ≠ 0} : Set (Plan.Key n)) := by
  rintro c ⟨hc,ac⟩ d ⟨hd,ad⟩ eq
  have eq' := congrArg Prod.fst eq
  have pos := congrArg Prod.snd eq
  obtain ⟨l,t⟩ := length (valid c hc)
  obtain ⟨u,p⟩ := length (valid d hd)
  apply uniq hc hd
  refine Prod.ext eq' (Prod.ext
    (same (seen ac).1 (seen ad).1 (l.trans u.symm) (l.le.trans (Nat.sub_le _ _))) ?_)
  funext i
  change c.2.1.2 i = d.2.1.2 i
  by_cases j : i∈U
  · have sameAt := congrFun pos i
    have lag : (c.2.1.2 i).lag=(d.2.1.2 i).lag := congrArg Prod.fst sameAt
    have off : (c.2.1.2 i).offset=(d.2.1.2 i).offset := congrArg Prod.snd sameAt
    have t' := t i j
    have p' := p i j
    have be := same ((seen ac).2 i j) ((seen ad).2 i j) (by omega) (by omega)
    generalize c.2.1.2 i=a at lag off be ⊢
    generalize d.2.1.2 i=b at lag off be ⊢
    cases a;cases b;congr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a⟩ := valid c hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b⟩ := valid d hd
  exact (a i j).trans (b i j).symm
#print axioms noDouble
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

