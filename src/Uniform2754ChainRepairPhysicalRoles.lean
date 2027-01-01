import Uniform2754ChainRepairPhysicalPartition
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


namespace Forest.Physical
open Return.OrbitBill
variable {j h : ℕ}

theorem exactRoles (x : Ticket) (b : Bucket n) (both : HighSource.sides k x j b)
    (xs : List (Cover.Mark (Fin n))) (e : realization k x j h b xs)
    (short : h≤10) :
    ∃ f : Fin (xs.map Cover.forget).length ↪ Fin n,
      fixedRole k x j (xs.map Cover.forget) f b := by
  have inj : Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
    have u (i : Fin xs.length) := (Band.Trail.after _ e _ (List.get_mem xs i)).1
    have v (i : Fin xs.length) : (xs.get i).i≤9 := by
      have m : (xs.get i).i < h := (u i).1
      omega
    intro i l h'
    apply Band.inject e
    have a := (u i).2
    change (xs.get i).key = (xs.get l).key at h'
    rw [h'] at a
    obtain ⟨m,p⟩ := FrameOf.oneMark a (u l).2 (v i) (v l)
    change R h (xs.get i).i (xs.get i).x = R h (xs.get l).i (xs.get l).x
    rw [m,p]
  let c : Fin (xs.map Cover.forget).length ≃ Fin xs.length := finCongr (List.length_map _)
  let f : Fin xs.length ↪ Fin n := ⟨_,inj⟩
  refine ⟨c.toEmbedding.trans f,both,?_⟩
  intro i
  let z := xs.get (c i)
  have a : (xs.map Cover.forget).get i = Cover.forget z := by simp [List.get_eq_getElem,z,c]
  rw [a]
  exact (Cover.Band.Trail.after _ e _ (List.get_mem xs (c i))).1.2.2.2

def choices (h n : ℕ) (m : Fin 9) :=
  if m.val < 8 then templates h (m.val+3) else (Icc 11 n).biUnion (templates h)

theorem roleCost (hi : j<44) (m : Fin 9) (small : m.val < 8 ∨ 35 ≤ j) :
    piece k n j m ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ choices (span j) n m,roleQuote k y j n hi g) := by
  by_cases hm : m.val < 8
  · simp only [choices,if_pos hm]
    exact shortClass k n j _ _ hi m hm
  have hj : span j ≤ 10 := by unfold span;omega
  refine casesCost k n _ (fun _ => choices (span j) n m)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y j g f b)
    (fun y => roleQuote k y j n hi) ?_ (fun y g _ => roleCeiling k y j hi g)
  intro y b e
  have len := (counted k n j _ (span_le j) y b _ e).2.2 (by omega)
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
  have key := Cover.enumerated w (span_le j)
  obtain ⟨f,hf⟩ := exactRoles y b (k:=k) (j:=j)
    ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ _ w hj
  have bound := Fintype.card_le_of_embedding f
  simp only [Fintype.card_fin,List.length_map] at bound
  refine ⟨_,?_,f,hf⟩
  rw [choices,if_neg hm,mem_biUnion]
  exact ⟨_,mem_Icc.mpr ⟨len,bound⟩,List.mem_toFinset.mpr key⟩
#print axioms roleCost
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

