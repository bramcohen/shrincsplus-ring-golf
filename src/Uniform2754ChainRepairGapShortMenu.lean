import Uniform2754ChainRepairGapTruncate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {z x : Core k} {b c : ℕ} {A S : Finset (Core k)}
    {M : ℚ} {r : Choice} {g : Status}

theorem reservedFirst : ∀ (i : Fin 4) (o a : Bool), ∀ r ∈ Choice.reserved i.val o a,
    r.shape.first=i.val := by decide

theorem shortSlot (v : Short b c z x r) (hc : c<4) (n : ℕ) (hn : n ≤ c) :
    slot (routeOf k x) (routeOf k z) (4*b) n=r.run.atSlot n := by
  unfold Short at v
  split at v
  · rename_i e
    rw [v n hn]
    cases r <;> simp [Choice.shape,Choice.run] at e ⊢
    rw [e];rfl
  obtain ⟨_,m⟩ := v
  split at m
  · have p := finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x
    rw [←m.2.1.2 n (by omega)]
    unfold slot event copied
    rw [p.1 _ (by omega),p.2 _ (by omega)]
  exact m.2.1.2 n (by omega)

theorem shortMenu (u : Package (routeOf k) Prod.fst (routeOf k z) S A b M g)
    (hb : b<11) (hc : c<4) (m : x∈S) {l : Role}
    (hl : ∀ i o,l=some (i,o) → i.val ≤ c)
    (e : assigned (routeOf k x) (routeOf k z) (4*b) l) :
    ∃ r∈offers g (Event.width k) b (flipWord (routeOf k z) (4*b)) l,Short b c z x r := by
  let y := complete b c z x
  have q := completePrefix (b:=b) (c:=c) z x
  have t := u.carry.depth
  have sub : ({y}:Finset (Core k))⊆A := by
    rw [singleton_subset_iff]
    exact u.stable x (u.carry.1 m) y ⟨fun i h => q.1 i (by omega),fun i h => q.2 i (by omega)⟩
  have old := u.carry.active sub (by
    intro v h
    rw [mem_singleton.mp h,←u.carry.2.1 x m]
    rw [q.1 (4*b) (by omega)])
  have yrole : assigned (routeOf k y) (routeOf k z) (4*b) l := by
    rcases l with _ | ⟨i,o⟩
    · trivial
    have := hl i o rfl
    exact ⟨e.1,(q.1 _ (by omega)).symm.trans e.2⟩
  obtain ⟨i,h⟩ := Paired.cover (widthOK k)
    (show ((routeOf k z).site 0).val<Event.width k from z.1.isLt)
    (fun v h => u.width v (sub h)) hb old y (mem_singleton_self _) yrole
  obtain ⟨r,h,verified⟩ : ∃ r∈offers g (Event.width k) b (flipWord (routeOf k z) (4*b)) l,
      Choice.Matches (routeOf k y) (routeOf k z) (4*b) r :=
    ⟨_,List.get_mem _ i,(mem_filter.mp h).2⟩
  by_cases d : r.shape.first ≤ c
  · exact ⟨r,h,shortActive hc verified d⟩
  rcases l with _|⟨a,o⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    have no : g.live=false := by
      by_contra p
      simp [menu,Bool.eq_true_of_not_eq_false p,rootRuns] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact d (Nat.zero_le _)
    refine ⟨.plain .dark,by simp [offers,menu,no],?_⟩
    rw [Short,if_pos (show (Choice.plain Run.dark).shape=Run.dark from rfl)]
    intro t l
    unfold slot event
    rw [q.1 _ (by omega),q.2 _ (by omega)]
    refine (verified.1.2 t (by omega)).trans ?_
    cases s <;> simp only [Choice.shape,Choice.run,Run.first,Run.atSlot] at d ⊢ <;>
      (try split_ifs) <;> first | rfl | omega
  rw [offers] at h
  split at h
  · contradiction
  exact (d ((reservedFirst a o _ _ h).trans_le (hl a o rfl))).elim
#print axioms shortMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
