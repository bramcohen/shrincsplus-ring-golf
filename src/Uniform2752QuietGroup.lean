import Uniform2752QuietStep
import Uniform2752QuietPairRep

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {H X K P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype P]

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem sum_count (p : X → Path) (B : Finset X) (g : Site → ℚ) :
    ∑ y ∈ B, g ((p y).site 44) = ∑ s, (countSite p B s : ℚ) * g s := by
  rw [← sum_fiberwise (s := B) (g := fun y => (p y).site 44)]
  apply sum_congr rfl
  intro s _
  rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const]
  simp [countSite, nsmul_eq_mul]

def pairW (p : X → Path) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ) (c : Site)
    (Rp : Finset K) (m : K) (s1 s2 : Site) : ℚ :=
  if m ∈ Rp then Mb m * MU m * fill c (aU m) (qU m) s1 * fill c (aB m) (qB m) s2
  else ∑ q, (countSite p (A m q) s1 : ℚ) * (countSite p (B m q) s2 : ℚ)

theorem pair_fiber (p : X → Path) (A B : P → Finset X) (G : Site → Site → ℚ) :
    ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2 =
      ∑ q, ∑ a ∈ A q, ∑ b ∈ B q, G ((p a).site 44) ((p b).site 44) := by
  have h1 : ∀ s1 s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2 =
      ∑ q, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) := by
    intro s1 s2
    rw [sum_mul]
    exact sum_congr rfl fun q _ => by ring
  calc ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2
      = ∑ s1, ∑ s2, ∑ q, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) := by
        simp only [h1]
    _ = ∑ s1, ∑ q, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) :=
        sum_congr rfl fun s1 _ => sum_comm
    _ = ∑ q, ∑ s1, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) :=
        sum_comm
    _ = ∑ q, ∑ a ∈ A q, ∑ b ∈ B q, G ((p a).site 44) ((p b).site 44) := by
        refine sum_congr rfl fun q _ => ?_
        have h2 : ∀ s1, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) =
            (countSite p (A q) s1 : ℚ) * ∑ b ∈ B q, G s1 ((p b).site 44) := by
          intro s1
          rw [← mul_sum]
          exact congrArg _ (sum_count p (B q) (fun s2 => G s1 s2)).symm
        simp only [h2]
        exact (sum_count p (A q) (fun s1 => ∑ b ∈ B q, G s1 ((p b).site 44))).symm

theorem pair_hin (p : X → Path) (A B : P → Finset X)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset P)) A)
    (Mb MU : ℚ) (hMb : 0 ≤ Mb) (c : Site) (aB qB aU qU : ℚ)
    (hfB : ∀ s, 0 ≤ fill c aB qB s)
    (hBc : ∀ q, ((B q).card : ℚ) ≤ Mb)
    (hB : ∀ q, Bounds c (distribution p (B q) Mb c) aB qB)
    (hUc : ((univ.biUnion A).card : ℚ) ≤ MU)
    (hU : Bounds c (distribution p (univ.biUnion A) MU c) aU qU)
    (h1 h2 : H) (h12 : h1 ≠ h2) (e0 : H → Site) (F : (H → Site) → ℚ) (hF : ∀ e, 0 ≤ F e)
    (hflat1 : ∀ e s, s ≠ c → s ∉ regions c →
      F (Function.update e h1 s) = F (Function.update e h1 (c + 1)))
    (hmono1 : ∀ e, ∀ v ∈ regions c, F (Function.update e h1 (c + 1)) ≤ F (Function.update e h1 v))
    (hcen1 : ∀ e, F (Function.update e h1 (c + 1)) ≤ F (Function.update e h1 c))
    (hflat2 : ∀ e s, s ≠ c → s ∉ regions c →
      F (Function.update e h2 s) = F (Function.update e h2 (c + 1)))
    (hmono2 : ∀ e, ∀ v ∈ regions c, F (Function.update e h2 (c + 1)) ≤ F (Function.update e h2 v))
    (hcen2 : ∀ e, F (Function.update e h2 (c + 1)) ≤ F (Function.update e h2 c)) :
    ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) *
        F (Function.update (Function.update e0 h1 s1) h2 s2) ≤
      ∑ s1, ∑ s2, (Mb * MU * fill c aU qU s1 * fill c aB qB s2) *
        F (Function.update (Function.update e0 h1 s1) h2 s2) := by
  rw [pair_fiber p A B (fun s1 s2 => F (Function.update (Function.update e0 h1 s1) h2 s2))]
  have hg := pair_group_le p A B hdis Mb MU hMb c aB qB aU qU hfB hBc hB hUc hU h1 h2 h12 e0 F hF
    hflat1 hmono1 hcen1 hflat2 hmono2 hcen2
  refine hg.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun s1 _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s2 _ => by ring

structure FlatFn (c : Site) (F : (H → Site) → ℚ) : Prop where
  nn : ∀ e, 0 ≤ F e
  flat : ∀ e j s, s ≠ c → s ∉ regions c →
    F (Function.update e j s) = F (Function.update e j (c + 1))
  mono : ∀ e j, ∀ v ∈ regions c, F (Function.update e j (c + 1)) ≤ F (Function.update e j v)
  cen : ∀ e j, F (Function.update e j (c + 1)) ≤ F (Function.update e j c)

def groupPhi (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X) (M a q : H → ℚ)
    (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ)
    (F : (H → Site) → ℚ) (R : Finset H) (Rp : Finset K) : ℚ :=
  ∑ e : H → Site, (∏ h ∈ Sg, hybW p S M c a q R h (e h)) *
    (∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (e (h1 m)) (e (h2 m))) * F e

theorem hybW_nn (p : X → Path) (S : H → Finset X) (M a q : H → ℚ) (c : Site) (j : H)
    (hM : ((S j).card : ℚ) ≤ M j) (hb : Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (R : Finset H) (s : Site) : 0 ≤ hybW p S M c a q R j s := by
  unfold hybW
  split_ifs
  · exact mul_nonneg ((Nat.cast_nonneg _).trans hM) (fillPositive hb s)
  · positivity

theorem pairW_nn (p : X → Path) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ) (c : Site)
    (m : K) (hMb : 0 ≤ Mb m) (hMU : 0 ≤ MU m) (hfU : ∀ s, 0 ≤ fill c (aU m) (qU m) s)
    (hfB : ∀ s, 0 ≤ fill c (aB m) (qB m) s) (Rp : Finset K) (s1 s2 : Site) :
    0 ≤ pairW p A B Mb MU aB qB aU qU c Rp m s1 s2 := by
  unfold pairW
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg hMb hMU) (hfU s1)) (hfB s2)
  · exact sum_nonneg fun q _ => by positivity

theorem slot_inner (p : X → Path) (Bs : Finset X) (Ms : ℚ) (hM : (Bs.card : ℚ) ≤ Ms) (c : Site)
    (as qs : ℚ) (b : Bounds c (distribution p Bs Ms c) as qs) (G : Site → ℚ)
    (hG0 : 0 ≤ G (c + 1)) (hflat : ∀ s, s ≠ c → s ∉ regions c → G s = G (c + 1))
    (hmono : ∀ v ∈ regions c, G (c + 1) ≤ G v) (hcen : G (c + 1) ≤ G c) :
    ∑ s, (countSite p Bs s : ℚ) * G s ≤ ∑ s, (Ms * fill c as qs s) * G s := by
  have hrep := replace_slot p Bs Ms hM c as qs b G hG0 hflat hmono hcen
  rw [sum_count p Bs G] at hrep
  calc _ ≤ _ := hrep
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring


theorem group_single_step (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (hFl : FlatFn c F)
    (hM : ∀ j ∈ Sg, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j ∈ Sg, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (hpair : ∀ m ∈ Mp, 0 ≤ Mb m ∧ 0 ≤ MU m ∧ (∀ s, 0 ≤ fill c (aU m) (qU m) s) ∧
      (∀ s, 0 ≤ fill c (aB m) (qB m) s))
    (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j) (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j)
    (R : Finset H) (Rp : Finset K) (h : H) (hh : h ∈ Sg) (hR : h ∉ R) :
    groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R Rp ≤
      groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F (insert h R) Rp := by
  unfold groupPhi
  let ν : (H → Site) → ℚ := fun e =>
    (∏ j ∈ Sg.erase h, hybW p S M c a q R j (e j)) *
      ∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (e (h1 m)) (e (h2 m))
  have hν0 : ∀ e, 0 ≤ ν e := fun e =>
    mul_nonneg (prod_nonneg fun j hj => hybW_nn p S M a q c j (hM j (mem_of_mem_erase hj))
      (hb j (mem_of_mem_erase hj)) R _)
      (prod_nonneg fun m hm => pairW_nn p A B Mb MU aB qB aU qU c m (hpair m hm).1
        (hpair m hm).2.1 (hpair m hm).2.2.1 (hpair m hm).2.2.2 Rp _ _)
  have hνu : ∀ e s, ν (Function.update e h s) = ν e := by
    intro e s
    show (∏ j ∈ Sg.erase h, hybW p S M c a q R j (Function.update e h s j)) *
        ∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (Function.update e h s (h1 m))
          (Function.update e h s (h2 m)) =
      (∏ j ∈ Sg.erase h, hybW p S M c a q R j (e j)) *
        ∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (e (h1 m)) (e (h2 m))
    congr 1
    · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    · exact prod_congr rfl fun m hm => by
        rw [Function.update_of_ne (hd1 m hm h hh), Function.update_of_ne (hd2 m hm h hh)]
  have hhn : ∀ s, hybW p S M c a q R h s = (countSite p (S h) s : ℚ) := by
    intro s; simp [hybW, hR]
  have hhy : ∀ s, hybW p S M c a q (insert h R) h s = M h * fill c (a h) (q h) s := by
    intro s; simp [hybW]
  have hrest : ∀ j ∈ Sg.erase h, ∀ s, hybW p S M c a q (insert h R) j s = hybW p S M c a q R j s := by
    intro j hj s
    have hne : j ≠ h := ne_of_mem_erase hj
    simp [hybW, hne]
  have hL : ∀ e : H → Site, (∏ j ∈ Sg, hybW p S M c a q R j (e j)) *
      (∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (e (h1 m)) (e (h2 m))) * F e =
      ν e * (countSite p (S h) (e h) : ℚ) * F e := by
    intro e
    rw [← Finset.mul_prod_erase Sg (fun j => hybW p S M c a q R j (e j)) hh, hhn]
    simp only [ν]
    ring
  have hRr : ∀ e : H → Site, (∏ j ∈ Sg, hybW p S M c a q (insert h R) j (e j)) *
      (∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m (e (h1 m)) (e (h2 m))) * F e =
      ν e * (M h * fill c (a h) (q h) (e h)) * F e := by
    intro e
    rw [← Finset.mul_prod_erase Sg (fun j => hybW p S M c a q (insert h R) j (e j)) hh, hhy]
    have hpr : ∏ j ∈ Sg.erase h, hybW p S M c a q (insert h R) j (e j) =
        ∏ j ∈ Sg.erase h, hybW p S M c a q R j (e j) :=
      prod_congr rfl fun j hj => hrest j hj _
    rw [hpr]
    simp only [ν]
    ring
  calc _ = ∑ e : H → Site, ν e * (countSite p (S h) (e h) : ℚ) * F e :=
        sum_congr rfl fun e _ => hL e
    _ ≤ ∑ e : H → Site, ν e * (M h * fill c (a h) (q h) (e h)) * F e :=
        quiet_slot_step h ν hν0 hνu (fun s => (countSite p (S h) s : ℚ))
          (fun s => M h * fill c (a h) (q h) s) F (fun e0 =>
            slot_inner p (S h) (M h) (hM h hh) c (a h) (q h) (hb h hh)
              (fun s => F (Function.update e0 h s)) (hFl.nn _)
              (fun s h1' h2' => hFl.flat e0 h s h1' h2') (fun v hv => hFl.mono e0 h v hv)
              (hFl.cen e0 h))
    _ = _ := (sum_congr rfl fun e _ => hRr e).symm

theorem singles_le (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (hFl : FlatFn c F)
    (hM : ∀ j ∈ Sg, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j ∈ Sg, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (hpair : ∀ m ∈ Mp, 0 ≤ Mb m ∧ 0 ≤ MU m ∧ (∀ s, 0 ≤ fill c (aU m) (qU m) s) ∧
      (∀ s, 0 ≤ fill c (aB m) (qB m) s))
    (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j) (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j)
    (Rp : Finset K) :
    ∀ R : Finset H, R ⊆ Sg →
      groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F ∅ Rp ≤
        groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R Rp := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _; exact le_rfl
  | insert h R hR ih =>
    intro hsub
    exact (ih ((subset_insert h R).trans hsub)).trans
      (group_single_step p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F hFl hM hb hpair hd1 hd2
        R Rp h (hsub (mem_insert_self h R)) hR)

end
end Short2755.Primary.RootGame.Alias29.Reentry
