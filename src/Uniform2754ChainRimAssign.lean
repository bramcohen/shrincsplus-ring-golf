import Uniform2754ChainRimReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}

variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]

variable {N : Type} [DecidableEq N]


def multiplier (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (g : D → Cost) (base : N → ℚ) : J → ℚ :=
  Function.extend k (fun n => if n ∈ U then base n * ∏ d ∈ V,if m d = n then (g d).2 else 1
    else 1) (fun _ => 1)

omit [Fintype J] [Fintype D] [DecidableEq D] [DecidableEq J] in
theorem multIn (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (g : D → Cost) (base : N → ℚ) (n : N) (hn : n ∈ U) :
    multiplier U V m k g base (k n) = base n * ∏ d ∈ V,if m d = n then (g d).2 else 1 := by
  rw [multiplier,k.injective.extend_apply,if_pos hn]

omit [Fintype J] [Fintype D] [DecidableEq D] in
theorem multOut (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (g : D → Cost) (base : N → ℚ) (j : J) (off : j ∉ U.image k) :
    multiplier U V m k g base j = 1 := by
  by_cases h : ∃ n,k n = j
  · obtain ⟨n,rfl⟩ := h
    rw [multiplier,k.injective.extend_apply,if_neg (show n ∉ U from fun hn => off (mem_image_of_mem k hn))]
  rw [multiplier,Function.extend_apply' _ _ _ h]

theorem assign (t : G ↪ J) (L : List D) (M : List G)
    (nd : L.Nodup) (full : L.toFinset = univ) (nd' : M.Nodup) (full' : M.toFinset = univ)
    (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (shared : ∀ d,k (m d) ∈ univ.image t ↔ d ∈ V)
    (inPool : ∀ d,m d ∈ U)
    (cover : ∀ j ∈ rest (m.trans k) t,j ∉ U.image k)
    (g : D → Cost) (y : G → Cost) (base : N → ℚ)
    (unpaid : J → Cost) (f : J → Bool → ℚ) (X : Vectors)
    (idle : ((rest (m.trans k) t).toList.map unpaid).Perm X)
    (ok : ∀ j ∈ rest (m.trans k) t,quoted 256 (f j) (1,unpaid j))
    (early : ∀ d ∉ V,quoted (earlyK q (Fintype.card D) (Fintype.card G))
      (f (k (m d))) (base (m d),g d))
    (later : ∀ i ∈ M.tail,quoted (lateK q (Fintype.card D) (Fintype.card G))
      (f (t i)) (multiplier U V m k g base (t i),y i))
    (first : ∀ i ∈ M.head?,quoted 12 (f (t i)) (multiplier U V m k g base (t i),y i)) :
    Seat q (Fintype.card D) (Fintype.card G) V.card f
      (Assignment.keep g V L ++ (M.map y ++ X)) ((∏ n ∈ U,base n)*Assignment.paid g V L) := by
  let rates := multiplier U V m k g base
  let K : J → ℚ × Cost := fun j =>
    (rates j,Function.extend t y (Function.extend (m.trans k) g unpaid) j)
  have last (i : G) : K (t i) = (rates (t i),y i) := by simp only [K,t.injective.extend_apply]
  have fst (d : D) (hd : d ∉ V) : K (k (m d)) = (base (m d),g d) := by
    have no : ¬∃ i,t i = k (m d) := fun ⟨i,e⟩ =>
      hd ((shared d).mp (mem_image.mpr ⟨i,mem_univ _,e⟩))
    have no' : ∀ i ∈ V,m i ≠ m d := fun i hi e => hd (m.injective e ▸ hi)
    have eq : Function.extend (m.trans k) g unpaid (k (m d)) = g d :=
      (m.trans k).injective.extend_apply _ _ d
    simp only [K,rates,multIn U V m k g base _ (inPool d),plainProd V m g _ no',mul_one,
      Function.extend_apply' _ _ _ no,eq]
  have free (j : J) (hj : j ∈ rest (m.trans k) t) : K j = (1,unpaid j) := by
    have a := mem_compl.mp hj
    have a1 : ¬∃ i,t i = j := fun ⟨i,e⟩ => a (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    have a2 : ¬∃ i,(m.trans k) i = j := fun ⟨i,e⟩ => a (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    simp only [K,rates,multOut U V m k g base j (cover j hj),Function.extend_apply' _ _ _ a1,
      Function.extend_apply' _ _ _ a2]
  refine receipt t L M nd full nd' full' U V m k shared (fun d _ => inPool d)
    g y base K f X (multOut U V m k g base) (multIn U V m k g base) (fun d hd => congrArg Prod.snd (fst d hd))
    (fun i => congrArg Prod.snd (last i)) ?_ ?_ ?_ ?_ ?_
  · rw [List.map_map,Function.comp_def,List.map_congr_left (g:=unpaid) (fun j hj =>
      congrArg Prod.snd (free j (mem_toList.mp hj)))]
    exact idle
  · intro j hj; rw [free j hj];exact ok j hj
  · intro d hd;rw [fst d hd];exact early d hd
  · intro i hi;rw [last];exact later i hi
  intro i hi;rw [last];exact first i hi

#print axioms assign
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
