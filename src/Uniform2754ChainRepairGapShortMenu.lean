import Uniform2754ChainRepairGapSurvivor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
variable {k : Fin 3} {z x : Core k} {b c : ℕ} {r : Choice}

def complete (b c : ℕ) (z x : Core k) :=
  if followsOn b c z x then copied b c z x else x

def Short (b c : ℕ) (z x : Core k) (r : Choice) :=
  if r.shape=.dark then
    ∀ t ≤ c,slot (routeOf k x) (routeOf k z) (4*b) t=.silent
  else r.shape.first ≤ c ∧
    if (r.shape.atSlot 3).live then survives b c z x r
    else r.shape.finalBit ≤ c+1 ∧ Choice.Matches (routeOf k x) (routeOf k z) (4*b) r

theorem completePrefix (z x : Core k) :
    Prefix (4*b+c+1) (routeOf k x) (routeOf k (complete b c z x)) := by
  unfold complete
  split
  · exact finishPrefix ..
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem currentEnd (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r)
    (first : r.shape.first ≤ c) :
    (r.shape.atSlot 3).live=true ↔ followsOn b c z x := by
  have center : (r.run.atSlot c).live=true ↔ followsOn b c z x := by
    rw [←m.1.2 c hc,carry,sameCenter,←Nat.add_assoc,
      ←(completePrefix z x).1 _ le_rfl]
    rfl
  rw [Choice.finish m,←(current _ _ m.1).2]
  constructor
  · intro e
    apply center.mp
    rw [(current _ _ m.1).2] at e
    have v := m.1.1
    have l : r.run.first ≤ c := by
      cases r with
      | plain _ => exact first
      | muted i o t => simp [Choice.run,Run.atSlot,Event.live] at e
    cases u : r.run <;> simp only [u,Run.first,Run.atSlot,Run.valid] at v e l ⊢ <;>
      (try split_ifs at e ⊢) <;> first | rfl | contradiction | omega
  intro h
  rw [complete,if_pos h]
  unfold copied
  have q := (finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x).1 _ le_rfl
  by_cases he : c=3
  · rw [show 4*(b+1)=4*b+c+1 by omega]
    exact q.symm.trans h
  obtain ⟨a,v⟩ := finishJoin (u:=4*b+c+1) (v:=4*b+4) z x h (4*b+3) (by omega) (by omega)
  rw [show 4*(b+1)=4*b+3+1 by omega,Path.follows,(routeOf k z).follows (4*b+3),a,v]

theorem shortActive (hc : c<4) (m : Choice.Matches (routeOf k (complete b c z x))
      (routeOf k z) (4*b) r) (first : r.shape.first ≤ c) : Short b c z x r := by
  have nd : r.shape≠.dark := by intro q;rw [q,Run.first] at first;omega
  rw [Short,if_neg nd]
  refine ⟨first,?_⟩
  by_cases e : followsOn b c z x
  · rw [if_pos ((currentEnd hc m first).mpr e)]
    exact ⟨e,by simpa only [complete,if_pos e] using m⟩
  rw [if_neg (mt (currentEnd hc m first).mp e)]
  have h : Choice.Matches (routeOf k x) (routeOf k z) (4*b) r := by
    simpa only [complete,if_neg e] using m
  refine ⟨?_,h⟩
  have ne : (r.run.atSlot c).live≠true := by
    change ¬ _ = true
    rw [←h.1.2 c hc,carry,sameCenter,←Nat.add_assoc];exact e
  have v := Choice.valid h
  cases r with
  | muted i o m => simp [Choice.shape,Run.first,Run.finalBit] at first ⊢;omega
  | plain r =>
    cases r <;> simp only [Choice.run,Choice.shape,Run.first,Run.finalBit,Run.atSlot,
      Run.valid] at v first ne ⊢ <;> (try split_ifs at ne) <;> first | contradiction | omega
#print axioms shortActive
end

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
