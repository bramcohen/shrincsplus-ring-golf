import Uniform2754HighSourceOrderedEventOrdEarlyFrameOrder
import Uniform2754HighSourceOrderedEventOrdEarlyPriority
import Uniform2754HighSourceOrderedEventOrdEarlySelection
import Uniform2754HighSourceOrderedEventOrdEarlyGroups

/-! At each site there is an admissible mask containing all the
encoded node and counter values used by its guards. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

def siteGroup (rs : List Ref) (p : Pin) : List Skeleton.Addr :=
  (rs.filter fun a => decide (a.pin = p)).map addr

theorem group_mem {rs : List Ref} {p : Pin} {d : Skeleton.Addr} :
    d ∈ siteGroup rs p ↔ ∃ a ∈ rs, a.pin = p ∧ a.addr = d := by
  simp [siteGroup,and_assoc]

theorem group_eq (path : ℕ → Site) (rs : List Ref) (t x : ℕ) (hx : x < 2049) :
    Skeleton.group (rs.map (frame path)) t x =
      siteGroup rs (t,Arm.point path t (x : Position)) := by
  have hp (c : Site) : (pos path t c).val = x ↔ c = Arm.point path t (x : Position) := by
    have hv : (pos path t (Arm.point path t (x : Position))).val = x := by
      rw [Arm.point_pos,ZMod.val_natCast,Nat.mod_eq_of_lt hx]
    exact ⟨fun h => (pos_bijective path t).1 (position_inj (h.trans hv.symm)),
      fun h => h.symm ▸ hv⟩
  have he (a : Ref) : ((frame path a).date == t && (frame path a).site == x) =
      decide (a.pin = (t,Arm.point path t (x : Position))) := by
    by_cases h : a.t+1 = t
    · apply Bool.eq_iff_iff.mpr; simp [frame,pin,h,hp]
    simp [frame,pin,h]
  unfold Skeleton.group siteGroup
  rw [List.filter_map,List.map_map]
  simp only [Function.comp_def,he]
  rfl

variable {path : ℕ → Site} {bit : ℕ → Bool} {A : Finset Pin} {E : Field}
  {zs : List Shape}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit
local notation "rs" => refs Q W 0 L

theorem site_choice (hp : ∀ t, path (t+1) = step (path t) (bit t)) (ha : A ⊆ W) (hz : zs ∈ Arm.routes L)
    (hc : Choice.score A (Arm.outcome Q E A L zs) ≠ 0) (p : Pin) (ht : 11 ≤ p.1) :
    ∃ d : Option Skeleton.Addr,
      (∀ a, d = some a → a ∈ siteGroup rs p ∧ Skeleton.permitted (siteGroup rs p) a) ∧
      decide (p ∈ A) = d.isSome ∧
      (Skeleton.wild p.1 d = false → ∀ a ∈ siteGroup rs p, onBit zs a = Skeleton.chosen d a) := by
  obtain ⟨ho,_,hn⟩ := Arm.forest_score ha hz hc
  have hf : ∀ a ∈ Arm.forest Q W L zs, Row.final a := Arm.forest_final
    (fun _ h => Arm.depth_bound ((Arm.ordered_perm path bit hp).mem_iff.mp h)) hz
  rw [forest_eq _ _ hz] at ho hn hf
  by_cases h : p ∈ A
  · obtain ⟨a,hma,hpa,hya,hu⟩ := unique_selected (hn p h)
    refine ⟨some a.addr,?_,by simp [h],?_⟩
    · intro d heq
      have hde := Option.some.inj heq
      subst d
      refine ⟨group_mem.mpr ⟨a,hma,hpa,rfl⟩,?_⟩
      have he : 10 ≤ a.t := by rw [← hpa] at ht; unfold pin at ht; omega
      have ha' := (ordered_direct path bit a hma he).1
      have hv := (ho (a.read zs) (List.mem_map.mpr ⟨a,hma,rfl⟩)).2 hya
        (show a.pin ∈ A from hpa.symm ▸ h)
      rcases hv with hd | hd
      · have hx := ha'.mpr hd
        simp [Skeleton.permitted,addr,hx]
      have hno : ∀ u ∈ siteGroup rs p, u.2 ≠ [] := by
        intro u hm
        obtain ⟨v,hmv,hpv,rfl⟩ := group_mem.mp hm
        have he' := hpv.trans hpa.symm
        have hd' : v.t = a.t := Nat.succ.inj (congrArg Prod.fst he')
        have hx : v.child = a.child := congrArg Prod.snd he'
        obtain ⟨hr,hk⟩ := ordered_direct path bit v hmv (hd'.symm ▸ he)
        intro hempty
        have hv' := hr.mp hempty
        rw [hx] at hk
        rw [hd'] at hv'
        exact hd v.parent hk hv'
      have he : ((siteGroup rs p).any fun d => d.2.isEmpty) ≠ true := by
        intro hg
        obtain ⟨j,hj,hem⟩ := List.any_eq_true.mp hg
        exact hno j hj (List.isEmpty_iff.mp hem)
      have hh := Bool.eq_false_iff.mpr he
      rw [Skeleton.permitted,hh]; simp
    intro _ u hm
    obtain ⟨v,hv,hp,rfl⟩ := group_mem.mp hm
    exact hu v hv hp
  refine ⟨none,by simp,by simp [h],?_⟩
  intro hw u hm
  obtain ⟨v,hv,hp,rfl⟩ := group_mem.mp hm
  have he : p.1 = 13 := by simpa [Skeleton.wild] using hw
  have hv' : v.read zs ∈ (rs).map (read zs) := List.mem_map.mpr ⟨v,hv,rfl⟩
  have h0 : onBit zs v.addr ≠ true := by
    intro hy
    have hm : v.pin ∈ A := Row.final_flag (hf _ hv') (ho _ hv')
      ((congrArg Prod.fst hp).trans he) hy
    exact h (hp ▸ hm)
  simp [Skeleton.chosen,h0]

#print axioms site_choice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
