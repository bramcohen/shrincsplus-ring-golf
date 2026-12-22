import Uniform2754ChainThreeTargetBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix




namespace WordCount
open Paths

abbrev Digit (i : Fin 11) := Fin (radix i.val)
abbrev Draw (n : ℕ) (i : Fin 11) := Paired.Row (Fin n) i
abbrev Tests (n : ℕ) := List (ℕ × Slot n)
variable {i : Fin 11}

def serves (z : Draw n i) (t : ℕ) (c : Slot n) :=
  c.success (fun l => digitAt i.val (z.1 l) t) (digitAt i.val z.2 t)

def fails (L : Tests n) (z : Draw n i) :=
  ∀ e ∈ L, ¬ serves z e.1 e.2

def masks (L : Tests n) (i : Fin 11) (w : Digit i) (l : Fin n) :=
  univ.filter fun y : Digit i => ∀ e ∈ L, e.2.sends l →
    digitAt i.val y e.1 < digitAt i.val w e.1

def rectangle (L : Tests n) (i : Fin 11) :=
  if ∃ e ∈ L, e.2.served then 0 else
    ∑ w : Digit i, ∏ l, (masks L i w l).card

theorem failSet (L : Tests n) (i : Fin 11) :
    (univ.filter (fun z : Draw n i => fails L z)).card = rectangle L i := by
  unfold rectangle
  split
  next h =>
    obtain ⟨e,m,s⟩ := h
    rw [card_eq_zero]
    exact eq_empty_of_forall_notMem fun z hz => (mem_filter.mp hz).2 e m (.inl s)
  next h =>
    rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro w _
    rw [←Fintype.card_piFinset]
    let put : (Fin n → Digit i) ↪ Draw n i :=
      ⟨fun a => (a,w),fun a b eq => congrArg Prod.fst eq⟩
    rw [←card_map put]
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_map,Fintype.mem_piFinset,masks]
    constructor
    · rintro ⟨f,e⟩
      refine ⟨z.1,?_,Prod.ext rfl e.symm⟩
      intro l p m s
      rw [←e]
      exact lt_of_not_ge fun v => f p m (.inr ⟨l,s,v⟩)
    rintro ⟨a,u,rfl⟩
    refine ⟨fun p m v => ?_,rfl⟩
    rcases v with v|⟨l,s,v⟩
    · exact h ⟨p,m,v⟩
    exact not_le.mpr (u l p m s) v

#print axioms failSet


def accepts (m : ℕ → Demand n) (z : Draw n i) (t : ℕ) :=
  Demand.admits (fun l => digitAt i.val (z.1 l) t) (digitAt i.val z.2 t) (m t)

def total (i : Fin 11) (m : ℕ → Demand n) : List ℕ → Tests n → ℕ
  | [],L => rectangle L i
  | t::ts,L =>
    match m t with
    | .skip => total i m ts L
    | .miss c => total i m ts ((t,c)::L)
    | .pass c => total i m ts L - total i m ts ((t,c)::L)

def kept (i : Fin 11) (m : ℕ → Demand n) (ts : List ℕ) (L : Tests n) :=
  univ.filter fun z : Draw n i => fails L z ∧ ∀ t ∈ ts, accepts m z t

theorem memKept (i : Fin 11) (m : ℕ → Demand n) (ts : List ℕ) (L : Tests n)
    (z : Draw n i) : z ∈ kept i m ts L ↔ fails L z ∧ ∀ t ∈ ts, accepts m z t :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem splitOff (i : Fin 11) (m : ℕ → Demand n) (ts : List ℕ) (L : Tests n)
    (t : ℕ) (c : Slot n) :
    kept i m ts ((t,c)::L) =
      (kept i m ts L).filter (fun z => ¬ serves z t c) := by
  ext z
  simp only [memKept,mem_filter,fails,List.forall_mem_cons]
  tauto

theorem count (i : Fin 11) (m : ℕ → Demand n) (ts : List ℕ) (L : Tests n) :
    (kept i m ts L).card = total i m ts L := by
  induction ts generalizing L with
  | nil =>
    simp only [kept,List.not_mem_nil,false_implies,forall_const,and_true,total]
    exact failSet L i
  | cons t ts ih =>
    rw [total]
    cases e : m t with
    | skip =>
      rw [←ih]
      congr 1
      ext z
      simp only [memKept,List.forall_mem_cons]
      have p : accepts m z t := by rw [accepts,e];trivial
      simp only [p,true_and]
    | miss c =>
      simp only [←ih]
      rw [splitOff]
      congr 1
      ext z
      simp only [memKept,mem_filter,List.forall_mem_cons]
      have a : accepts m z t ↔ ¬serves z t c := by rw [accepts,e];rfl
      tauto
    | pass c =>
      simp only [←ih]
      rw [splitOff]
      have eq : kept i m (t::ts) L = (kept i m ts L).filter (fun z => serves z t c) := by
        ext z
        simp only [memKept,mem_filter,List.forall_mem_cons]
        have a : accepts m z t ↔ serves z t c := by rw [accepts,e];rfl
        tauto
      rw [eq,←card_filter_add_card_filter_not (s:=kept i m ts L) (fun z => serves z t c)]
      omega

#print axioms count


def times (d : ℕ) (i : Fin 11) := (List.range d).filter fun t => decide (t/4 = i.val)

theorem shortTimes (d : ℕ) (i : Fin 11) : (times d i).length ≤ 4 := by
  have h : (times d i).Nodup := List.nodup_range.filter _
  rw [←List.toFinset_card_of_nodup h]
  have sub : (times d i).toFinset ⊆ Ico (4*i.val) (4*i.val+4) := by
    intro t m
    simp only [List.mem_toFinset,times,List.mem_filter,decide_eq_true_eq] at m
    exact mem_Ico.mpr (by omega)
  apply le_trans (card_le_card sub)
  rw [Nat.card_Ico]
  omega

theorem choicesCard (d : ℕ) (m : ℕ → Demand n) (i : Fin 11) :
    (choices d m i).card = total i m (times d i) [] := by
  rw [←count]
  congr 1
  ext z
  simp only [choices,memKept,mem_filter,times,List.mem_filter,List.mem_range,
    decide_eq_true_eq,fails,List.not_mem_nil,false_implies,accepts,mem_univ,true_and]
  exact ⟨fun h => ⟨fun _ => trivial,fun t m => h t m.1 m.2⟩,fun h t l e => h.2 t ⟨l,e⟩⟩

theorem profileCodes (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (v : Profile n j) (p : Atom n) :
    (v.pool s hj g k p).codes.card =
      OwnerCode.copies k ^ (n+1) * ((∏ i : Fin 11, total i (schedule j g p.1.val v.traces)
        (times (alignedStart j) i) []) * Fintype.card (Leftovers (n+1))) := by
  change (codes k {v.owner} (drawSet (choices (alignedStart j)
    (schedule j g p.1.val v.traces)))).card = _
  simp only [recordCard,card_singleton,one_mul,choicesCard]

#print axioms choicesCard
#print axioms profileCodes

end WordCount
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
