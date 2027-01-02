import Uniform2754ChainRepairDecode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
theorem independent {I X : Type} [DecidableEq I] [Fintype I] [Fintype X] (f : I → X → ℚ) :
    avg (fun a : I → X => ∏ i,f i (a i)) = ∏ i,avg (f i) := by
  classical
  unfold avg
  rw [←Fintype.prod_sum f,Finset.prod_div_distrib,Fintype.card_fun,Nat.cast_pow,
    prod_const,card_univ]

abbrev Tape := Fin 46 → Bool

def exposes (ys : List Bool) (a : Tape) : ℚ :=
  ∏ i : Fin 46, if i.val < ys.length then Masks.ind (a i=ys.reverse[i.val]?.getD false) else 1

theorem count (ys : List Bool) (h : ys.length ≤ 46) :
    (univ.filter fun i : Fin 46 => i.val < ys.length).card = ys.length := by
  let f : Fin ys.length → Fin 46 := fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have e : (univ.filter fun i : Fin 46 => i.val < ys.length) = univ.image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun m => ⟨⟨i.val,m⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.isLt⟩
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (congrArg (@Fin.val 46) eq)
  rw [e,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem fee (ys : List Bool) (h : ys.length ≤ 46) : avg (exposes ys) = 1/2^ys.length := by
  let g : Fin 46 → Bool → ℚ := fun i b =>
    if i.val<ys.length then Masks.ind (b=ys.reverse[i.val]?.getD false) else 1
  have one (i : Fin 46) : avg (g i) = if i.val<ys.length then (1:ℚ)/2 else 1 := by
    unfold avg
    by_cases t : i.val<ys.length <;> cases a : ys.reverse[i.val]?.getD false <;>
      norm_num [Fintype.sum_bool,g,t,a,Masks.ind]
  change avg (fun a : Fin 46 → Bool => ∏ i,g i (a i)) = _
  rw [independent g]
  simp_rw [one]
  rw [←prod_filter,prod_const,count ys h,div_pow,one_pow]

abbrev Draw (n : ℕ) := Tape × (Fin n → Tape)
def score (U : Finset (Fin n)) (s : Shape n) (r : Draw n) : ℚ :=
  exposes s.1 r.1 * ∏ i : Fin n, if i∈U then exposes (s.2 i).bits (r.2 i) else 1

theorem split {I J : Type} [Fintype I] [Fintype J] (f : I → ℚ) (g : J → ℚ) :
    avg (fun a : I × J => f a.1 * g a.2) = avg f * avg g := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp_rw [mul_sum]

theorem exactCost (U : Finset (Fin n)) (s : Shape n)
    (t : s.1.length ≤ 46) (j : ∀ i∈U,(s.2 i).bits.length ≤ 46) :
    avg (score U s) = Plan.cost U s := by
  let g : Fin n → Tape → ℚ := fun i a => if i∈U then exposes (s.2 i).bits a else 1
  have one (i) : avg (g i) = if i∈U then (1:ℚ)/2^(s.2 i).bits.length else 1 := by
    by_cases t : i∈U
    · simpa only [g,t,if_true] using fee _ (j i t)
    simp [avg,g,t,Tape]
  change avg (fun a : Tape × (Fin n → Tape) => exposes s.1 a.1 * ∏ i,g i (a.2 i)) = _
  rw [split (exposes s.1) (fun a : Fin n → Tape => ∏ i,g i (a i)),independent g,fee _ t]
  simp_rw [one]
  rw [←prod_filter,show univ.filter (fun i => i ∈ U)=U from by ext;simp,
      prod_div_distrib,prod_const_one,Plan.cost,mul_one_div]
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins

theorem paid {ys : List Bool} {a : Tape} (h : exposes ys a ≠ 0) : exposes ys a = 1 := by
  unfold exposes
  apply prod_eq_one
  intro i hi
  by_cases m : i.val < ys.length
  · have t : i.val<ys.reverse.length := by simpa
    have g := forced h i.val t i.isLt
    rw [if_pos m,List.getElem?_eq_getElem t,Option.getD_some,Masks.ind,if_pos g.symm]
  exact if_neg m

theorem scored {U : Finset (Fin n)} {s : Shape n} {r : Draw n}
    (h : score U s r ≠ 0) : score U s r = 1 := by
  rw [score,paid (seen h).1,one_mul]
  refine prod_eq_one fun i _ => ?_
  split
  · rename_i m
    exact paid ((seen h).2 i m)
  rfl

def live (U : Finset (Fin n)) (W : Finset (Plan.Key n)) (r : Draw n) :=
  W.filter fun e => score U e.2.1 r ≠ 0

theorem replay {U : Finset (Fin n)} {W : Finset (Plan.Key n)} {q z : ℕ} {v : DrawRanks n}
    (valid : ∀ e∈W,Plan.realizedRow q z B k U v e) :
    (∑ e∈W,e.2.2 * Plan.cost U e.2.1) =
      avg (fun r => ∑ e∈live U W r,e.2.2) := by
  have eq (r : Draw n) : (∑ e∈live U W r,e.2.2) = ∑ e∈W, e.2.2 * score U e.2.1 r := by
    rw [live,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h
      rw [scored h,mul_one]
    rename_i h
    rw [not_ne_iff.mp h,mul_zero]
  simp_rw [eq]
  unfold avg
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨t,g⟩ := length (valid i hi)
  have ex := exactCost U i.2.1 (by omega) (fun j hj => by have hh := g j hj;omega)
  unfold avg at ex
  rw [←mul_sum,mul_div_assoc,ex]

def sufficient (q z n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Draw n → Finset (Plan.Key n),
    (∀ v r,∀ e∈W v r,Plan.realizedRow q z B k U v e ∧ score U e.2.1 r = 1) →
    (∀ v r,Set.InjOn address (W v r : Set (Plan.Key n))) →
    avg (fun v => avg (fun r => ∑ e∈W v r,e.2.2)) ≤ C U.card * U.card.factorial

theorem close {q z : ℕ} {C : ℕ → ℚ} (h : sufficient q z n k B C) :
    Plan.repairedCeiling q z n k B C := by
  intro U W valid uniq
  have eq (v) := replay (valid v)
  simp_rw [eq]
  refine h U (fun v => live U (W v)) ?_ ?_
  · intro v r e m
    obtain ⟨p,q⟩ := mem_filter.mp m
    exact ⟨valid v e p,scored q⟩
  intro v r i hi j hj e
  exact noDouble (valid v) (uniq v) r (mem_filter.mp hi) (mem_filter.mp hj) e
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
