import Uniform2754OutsideTriplePhysicalScreen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {n j d : ℕ} {k : Fin 3} {r x : Ticket} {a : Bucket n} {v : Names n}
    {h : Fin n} {t : ℕ} {ys : List Bool}

theorem earlyRoot {z : Site} (p : pins j k a r v)
    (bs : List Bool) (inside : Inside (firstFrame k r j) d z) (lo : 2 ≤ d)
    (hi : d+bs.length ≤ 9)
    (hit : visitsBranch (Event.path k (a (v.2 i))) bs (j+1+d) z) :
    (Event.path k (a (v.2 i))).site (j+1+d) = z := by
  induction bs generalizing d z with
  | nil => exact False.elim hit
  | cons b bs ih =>
    rw [List.length_cons] at hi
    rw [visitsBranch] at hit
    rcases hit with hit|hit
    · exact hit
    have e := ih (inside.child b) (by omega) (by omega) hit
    rw [show j+1+(d+1)=j+1+d+1 by omega,Path.follows] at e
    refine ((earlyPair (i:=i) p inside lo (by omega) (by omega) b).mp ?_).2
    rw [←e]
    exact pairStep ..

/-- Every early branch visit already entails a direct root visit. For d=2
the earlier send at age one is kept for all labels. -/
def pruned (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket)
    (d : ℕ) (ys : List Bool) :=
  let z := Sibling (Event.path k r) (j+d)
  let pre := ys.take (9-d)
  let post := ys.drop (9-d)
  ((d=2 ∨ active j k r s i x) ∧ directBit k r x (j+d)) ∨
    branchHit (solo k x) () post (j+1+d+pre.length) (descend pre z)

theorem pruned_sound {s : Fin 3} (e : pruned j k r s i x d ys) :
    directBit k r x (j+d) ∨ branchHit (solo k x) () ys (j+d+1) (Sibling (Event.path k r) (j+d)) := by
  rcases e with ⟨_,h⟩|tail
  · exact Or.inl h
  exact selected_sound (i:=i) (s:=s) (Or.inr tail)

theorem pruned_complete (p : pins j k a r v) (lo : 2 ≤ d) (hi : d ≤ 8)
    (e : directBit k r (a (v.2 i)) (j+d) ∨
      branchHit (solo k (a (v.2 i))) () ys (j+d+1) (Sibling (Event.path k r) (j+d))) :
    pruned j k r v.1 i (a (v.2 i)) d ys := by
  have b := siblingBranch (i:=i) p (ys.take (9-d)) (ys.drop (9-d))
    lo (by rw [List.length_take];omega)
  rw [List.take_append_drop] at b
  rcases e with e|e
  · left
    refine ⟨?_,e⟩
    rcases lo.eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (active_iff.mpr (directInward p h hi e))
  rw [show j+d+1=j+1+d by omega] at e
  rcases b.mp e with ⟨q,visit⟩|tail
  · have z := earlyRoot (i:=i) p (ys.take (9-d)) (siblingInside (d:=d) (by omega)) lo
      (by rw [List.length_take];omega) visit
    rw [show j+1+d=j+d+1 by omega] at z
    exact Or.inl ⟨Or.inr (active_iff.mpr q),Or.inl ⟨(),z⟩⟩
  exact Or.inr tail

/-- The special rule looks only at the tested ticket, the target and the
ordered assignment. Earlier, terminal and cover tests remain unchanged. -/
def check (j : ℕ) (k : Fin 3) (r : Ticket) (v : Names n) (h : Fin n) (x : Ticket) :
    Probe → Prop
  | .later t ys =>
    if e : ∃ i,v.2 i=h then
      if 2 ≤ t-j ∧ t-j ≤ 8 then
        j ≤ t ∧ t < 44 ∧ ys.length=45-t ∧ pruned j k r v.1 e.choose x (t-j) ys
      else probe k j r x (.later t ys)
    else probe k j r x (.later t ys)
  | .early t b => probe k j r x (.early t b)
  | .last i => probe k j r x (.last i)
  | .cover z => probe k j r x (.cover z)

theorem check_sound (e : check j k r v h x (.later t ys)) :
    probe k j r x (.later t ys) := by
  rw [check] at e
  split at e
  · split at e
    · obtain ⟨l,u,w,s⟩ := e
      have p := pruned_sound s
      rw [Nat.add_sub_of_le l] at p
      exact ⟨l,u,w,p⟩
    exact e
  exact e

theorem check_complete (p : pins j k a r v) (e : probe k j r (a h) (.later t ys)) :
    check j k r v h (a h) (.later t ys) := by
  rw [check]
  split
  · rename_i z
    split
    · rename_i ok
      obtain ⟨l,u,w,s⟩ := e
      refine ⟨l,u,w,?_⟩
      have eq : v.2 z.choose=h := z.choose_spec
      rw [←congrArg a eq]
      apply pruned_complete p ok.1 ok.2
      rw [Nat.add_sub_of_le l,eq]
      exact s
    exact e
  exact e

def gather (j : ℕ) (k : Fin 3) (r : Ticket) (v : Names n) (a : Bucket n) (u : Probe) :=
  ∃ h,check j k r v h (a h) u

theorem admitted : pins j k a r v ↔
    acceptsProbes j (gather j k r v a) ∧ ∀ h,assigned k j r v h (a h) := by
  constructor
  · intro p
    obtain ⟨⟨lt,miss,past,later,last,cover⟩,named⟩ := (admission k j r a v).mp p
    refine ⟨⟨lt,miss,past,?_,last,cover⟩,named⟩
    intro i l u zs hz
    obtain ⟨h,e⟩ := later i l u zs hz
    exact ⟨h,check_complete p e⟩
  rintro ⟨⟨lt,miss,past,later,last,cover⟩,named⟩
  apply (admission k j r a v).mpr
  refine ⟨⟨lt,miss,past,?_,last,cover⟩,named⟩
  intro i l u zs hz
  obtain ⟨h,e⟩ := later i l u zs hz
  exact ⟨h,check_sound e⟩

theorem pinCost_eq (j : ℕ) (k : Fin 3) (v : Names n) :
    pinCost j k v = avg fun a : Bucket n => Load.unitCap k * avg fun r : Ticket =>
      Masks.ind (acceptsProbes j (gather j k r v a) ∧ ∀ h,assigned k j r v h (a h)) := by
  unfold pinCost
  simp_rw [admitted]

#print axioms earlyRoot
#print axioms pruned_complete
#print axioms admitted
#print axioms pinCost_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
