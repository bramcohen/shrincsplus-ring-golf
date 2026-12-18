import Uniform2754ChainOrderedProofGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {g : List Tile} {p : Fin 44}
structure Lineup (p : Fin 44) (g : List Tile) (xs : List (Cover.Mark (Fin n))) where
  c : Clock xs
  key : Fin g.length ↪ Fin n
  track : ∀ i : Fin g.length, ∃ l : Fin xs.length, l.val=i.val ∧ (xs.get l).key=key i
  mem : ∀ i, key i ∈ owners xs
  D : Fin n → ℕ
  starts : ∀ i, c.start (key i) = used g i
  days : ∀ i, D (key i) = farAge p i.val
  near : ∀ i : Fin g.length, i.val+1=g.length → key i=c.near.key

theorem lineup (p : Fin 44) (e : realization k x j h b xs) (hh : h ≤ 11) (hl : xs.length ≤ 11)
    (he : xs.map Cover.forget=g) (pos : 0 < g.length) : Nonempty (Lineup p g xs) := by
  have l : g.length=xs.length := by rw [←he,List.length_map]
  let entry := fun i : Fin g.length => xs.get (Fin.cast l i)
  let key : Fin g.length ↪ Fin n :=
    ⟨fun i => (entry i).key, (Cover.distinct e hh hl).comp (Fin.cast_injective l)⟩
  let r : Fin g.length := ⟨g.length-1,by omega⟩
  have hm (i : Fin g.length) : entry i ∈ xs := List.get_mem _ _
  obtain ⟨c,near,depth⟩ := buildClock e hh hl (entry r) (hm r)
  have label : key r=c.near.key := by rw [near];rfl
  have iff (i : Fin g.length) : key i=c.near.key ↔ i.val+1=g.length := by
    rw [←label,key.injective.eq_iff,Fin.ext_iff]
    unfold r; simp only;omega
  let D := Function.extend key (fun i => farAge p i.val) (fun _ => 0)
  refine ⟨⟨c,key,fun i => ⟨Fin.cast l i,rfl,rfl⟩,fun i => owns (hm i),D,?_,?_,fun i => (iff i).mpr⟩⟩
  · intro i
    unfold Clock.start used
    rw [if_congr (iff i) rfl rfl,show c.depth (key i)=(entry i).i from depth _ (hm i)]
    have eq : Cover.forget (entry i) = g.get i := by
      subst g
      simp only [entry,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
    rw [←eq]
    rfl
  exact fun i => key.injective.extend_apply _ _ i

theorem Lineup.product (w : Lineup p g xs) (S : Finset (Fin g.length)) :
    (∏ a ∈ S.map w.key, recent w.c w.D a) = ∏ i ∈ S, fee p g i := by
  rw [prod_map]
  apply prod_congr rfl
  intro i _
  unfold recent fee
  rw [w.starts,w.days,min_eq_right (by unfold farAge;split_ifs <;> omega)]
#print axioms lineup
#print axioms Lineup.product
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
