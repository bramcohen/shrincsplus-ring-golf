import Uniform2754ChainRimGroups
import Uniform2754ChainRimLayout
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

theorem receipt (t : G ↪ J) (L : List D) (M : List G)
    (nd : L.Nodup) (full : L.toFinset = univ) (nd' : M.Nodup) (full' : M.toFinset = univ)
    (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (shared : ∀ d,k (m d) ∈ univ.image t ↔ d ∈ V)
    (inPool : ∀ d ∈ V,m d ∈ U)
    (g : D → Cost) (y : G → Cost) (base : N → ℚ)
    (K : J → ℚ × Cost) (f : J → Bool → ℚ) (X : Vectors)
    (ordinary : ∀ j,j ∉ U.image k → (K j).1 = 1)
    (price : ∀ n ∈ U,(K (k n)).1 = base n * ∏ d ∈ V,if m d = n then (g d).2 else 1)
    (init : ∀ d ∉ V,(K (k (m d))).2 = g d)
    (late : ∀ i,(K (t i)).2 = y i)
    (idle : (((rest (m.trans k) t).toList.map K).map Prod.snd).Perm X)
    (ok : ∀ j ∈ rest (m.trans k) t,quoted 256 (f j) (K j))
    (early : ∀ d ∉ V,quoted (earlyK q (Fintype.card D) (Fintype.card G))
      (f (k (m d))) (K (k (m d))))
    (later : ∀ i ∈ M.tail,quoted (lateK q (Fintype.card D) (Fintype.card G))
      (f (t i)) (K (t i)))
    (first : ∀ i ∈ M.head?,quoted 12 (f (t i)) (K (t i))) :
    Seat q (Fintype.card D) (Fintype.card G) V.card f
      (Assignment.keep g V L ++ (M.map y ++ X)) ((∏ n ∈ U,base n)*Assignment.paid g V L) := by
  obtain ⟨uniq,all,lenA,lenZ⟩ := layout (m.trans k) t L M nd full nd' full' V shared
  refine byGroup (rest (m.trans k) t).toList ((L.filter (· ∉ V)).map (m.trans k)) (M.map t)
    (K:=K) ?_ lenZ.le ?_ ?_ ?_ ?_ uniq all (bookPrice (m.trans k) t L M V K g y _ X idle init late)
    (scalar U V m k g base K L nd full _ uniq all inPool ordinary price)
  · have := card_le_univ V
    omega
  · exact fun j hj => ok j (mem_toList.mp hj)
  · intro j hj
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
    exact early d (of_decide_eq_true (List.mem_filter.mp hd).2)
  · intro j hj
    rw [show (M.map t).tail = M.tail.map t by cases M <;> rfl] at hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact later i hi
  intro j hj
  rw [List.head?_map] at hj
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hj
  exact first i hi

#print axioms receipt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
