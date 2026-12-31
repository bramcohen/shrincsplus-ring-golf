import Alias29PortNode
import Alias29PortDisc
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
inductive Shp
 | tip (r : ℕ)
 | join (b n : ℕ) (l r : Shp)
namespace Shp
def cap : Shp → ℕ
 | tip r => r
 | join _ n _ _ => n
def Inp (N : Type) : Shp → Type
 | tip r => Fin r
 | join _ _ _ _ => N × N
def Orc (N V : Type) : Shp → Type
 | tip _ => Unit
 | join _ _ l r => (Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))
variable {N V : Type}
instance Inp.fin [Fintype N] : ∀ s, Fintype (Inp N s)
 | tip r => inferInstanceAs (Fintype (Fin r))
 | join _ _ _ _ => inferInstanceAs (Fintype (N × N))
instance Inp.dec [DecidableEq N] : ∀ s, DecidableEq (Inp N s)
 | tip r => inferInstanceAs (DecidableEq (Fin r))
 | join _ _ _ _ => inferInstanceAs (DecidableEq (N × N))
noncomputable instance Orc.fin [Fintype N] [DecidableEq N] [Fintype V] : ∀ s, Fintype (Orc N V s)
 | tip _ => inferInstanceAs (Fintype Unit)
 | join _ _ l r =>
   letI := Orc.fin l
   letI := Orc.fin r
   inferInstanceAs (Fintype ((Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))))
instance Orc.ne [Nonempty V] : ∀ s, Nonempty (Orc N V s)
 | tip _ => inferInstanceAs (Nonempty Unit)
 | join _ _ l r =>
   haveI := Orc.ne l
   haveI := Orc.ne r
   inferInstanceAs (Nonempty ((Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))))
end Shp
open Shp
section disc
variable {V : Type}
def tauH (r : V → V → Bool) (xs ys : List V) (T : ℕ) : ℕ :=
 #{s ∈ range (xs.length + ys.length) | (disc r xs ys s).length < T}
lemma disc_prefix (r : V → V → Bool) (xs ys : List V) {s s' : ℕ} (h : s ≤ s') :
  disc r xs ys s <+: disc r xs ys s' := by
 induction s', h using Nat.le_induction with
 | base => exact List.prefix_rfl
 | succ m _ ih => exact ih.trans (List.prefix_append _ _)
lemma lt_tauH (r : V → V → Bool) (xs ys : List V) (T s : ℕ) :
  s < tauH r xs ys T ↔ s < xs.length + ys.length ∧ (disc r xs ys s).length < T := by
 classical
 set K := xs.length + ys.length
 have dc : ∀ a b, a ≤ b → (disc r xs ys b).length < T → (disc r xs ys a).length < T :=
  fun a b h hb => ((disc_prefix r xs ys h).length_le).trans_lt hb
 constructor
 · intro h
   by_contra hc
   have : {u ∈ range K | (disc r xs ys u).length < T} ⊆ range s := by
    intro u hu
    rw [mem_filter, mem_range] at hu
    rw [mem_range]
    by_contra hus
    exact hc ⟨by omega, dc s u (by omega) hu.2⟩
   have := card_le_card this
   rw [card_range] at this
   exact absurd h (not_lt.2 this)
 · rintro ⟨h1, h2⟩
   have : range (s + 1) ⊆ {u ∈ range K | (disc r xs ys u).length < T} := by
    intro u hu
    rw [mem_range] at hu
    exact mem_filter.2 ⟨mem_range.2 (by omega), dc u s (by omega) h2⟩
   have := card_le_card this
   rw [card_range] at this
   exact this
lemma mem_take_of (l : List V) {i k : ℕ} {x : V} (h : i < k) (hx : l[i]? = some x) : x ∈ l.take k :=
 List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, if_pos h, hx])
lemma notMem_take_of (l : List V) (hl : l.Nodup) {i : ℕ} {x : V} (hx : l[i]? = some x) : x ∉ l.take i := by
 intro h
 obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
 rw [List.getElem?_take] at hj
 split_ifs at hj with hji
 obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hx
 obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hj
 have := (List.Nodup.getElem_inj_iff hl).1 (e1.trans e2.symm)
 omega
lemma mem_disc (r : V → V → Bool) (xs ys : List V) : ∀ s p, p ∈ disc r xs ys s →
  r p.1 p.2 = true ∧ p.1 ∈ xs.take ((s + 1) / 2) ∧ p.2 ∈ ys.take (s / 2)
 | 0, p, h => by simp [disc] at h
 | s + 1, p, h => by
   rcases List.mem_append.1 h with h | h
   · obtain ⟨a, b, c⟩ := mem_disc r xs ys s p h
     exact ⟨a, (List.take_subset_take_left xs (by omega)) b, (List.take_subset_take_left ys (by omega)) c⟩
   · unfold newp at h
     split_ifs at h with hs
     · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at h
       obtain ⟨x, hx, y, ⟨hy, e⟩, rfl⟩ := h
       refine ⟨e, ?_, (List.take_subset_take_left ys (by omega)) hy⟩
       exact mem_take_of xs (by omega) hx
     · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at h
       obtain ⟨y, hy, x, ⟨hx, e⟩, rfl⟩ := h
       refine ⟨e, (List.take_subset_take_left xs (by omega)) hx, ?_⟩
       exact mem_take_of ys (by omega) hy
lemma disc_nodup (r : V → V → Bool) (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup) :
  ∀ s, (disc r xs ys s).Nodup
 | 0 => List.nodup_nil
 | s + 1 => by
   refine List.nodup_append'.2 ⟨disc_nodup r xs ys hx hy s, ?_, ?_⟩
   · unfold newp
     split_ifs
     · cases xs[s / 2]? with
       | none => simp
       | some x =>
         simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
         exact ((hy.sublist (List.take_sublist _ _)).filter _).map fun a b h => (Prod.mk.inj h).2
     · cases ys[s / 2]? with
       | none => simp
       | some y =>
         simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
         exact ((hx.sublist (List.take_sublist _ _)).filter _).map fun a b h => (Prod.mk.inj h).1
   · intro p hp hq
     obtain ⟨_, h1, h2⟩ := mem_disc r xs ys s p hp
     unfold newp at hq
     split_ifs at hq with hs
     · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at hq
       obtain ⟨x, hx', y, _, rfl⟩ := hq
       rw [show (s + 1) / 2 = s / 2 by omega] at h1
       exact notMem_take_of xs hx hx' h1
     · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at hq
       obtain ⟨y, hy', x, _, rfl⟩ := hq
       exact notMem_take_of ys hy hy' h2
end disc
section values
variable {N V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
def eqr {b : ℕ} (res : N → Fin (2 ^ b)) (x y : N) : Bool := decide (res x = res y)
end values
end ShrincsGolfCandidate.Match
