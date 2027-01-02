import Uniform2752InteriorJointDated
import Uniform2752InteriorJointWindow
import Uniform2752InteriorBandMixShape

/-!
Monotonicity of `wmix`, `vmax`, `firstTerms`, `advRow`, `advance`, `mixRow`,
`rounded`, `flagStep`, `blockStep`, and `value` in the first-date mixing rows.

Replacing `upperRef q r m.first m.triple m.K` in `Dated.sieveTable` with any
entrywise upper bound `u r` of length at most `7` produces a valid `value`
upper bound for `Dated.kernel`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandValue Uniform2752InteriorBandFirstTerms
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandTargets
set_option autoImplicit false

/-! ### 1. Monotonicity of `wmix`, `vmax`, and `firstTerms` -/

theorem zipIdx_forall₂_le :
    ∀ {xs ys : List Nat} (k : Nat), List.Forall₂ (· ≤ ·) xs ys →
      List.Forall₂ (fun p q : Nat × Nat => p.1 ≤ q.1 ∧ p.2 = q.2)
        (xs.zipIdx k) (ys.zipIdx k)
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, k, .cons hxy htl =>
      .cons ⟨hxy, rfl⟩ (zipIdx_forall₂_le (k + 1) htl)

theorem sum_forall₂_le (f : Nat → Nat) :
    ∀ {xs ys : List (Nat × Nat)},
      List.Forall₂ (fun p q : Nat × Nat => p.1 ≤ q.1 ∧ p.2 = q.2) xs ys →
      (xs.map fun p => p.1 * f p.2).sum ≤ (ys.map fun p => p.1 * f p.2).sum
  | [], [], .nil => Nat.le_refl 0
  | _ :: _, _ :: _, .cons ⟨hle, heq⟩ htl => by
      simp only [List.map_cons, List.sum_cons, heq]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hle) (sum_forall₂_le f htl)

theorem getD_forall₂_le :
    ∀ {xs ys : List Nat} (i : Nat), List.Forall₂ (· ≤ ·) xs ys →
      xs.getD i 0 ≤ ys.getD i 0
  | [], [], _, .nil => Nat.le_refl 0
  | _ :: _, _ :: _, 0, .cons hxy _ => hxy
  | _ :: _, _ :: _, i + 1, .cons _ htl => getD_forall₂_le i htl

theorem unchanged_mono {v0 w0 : Nat} {xs ys : List Nat}
    (h0 : v0 ≤ w0) (hxs : List.Forall₂ (· ≤ ·) xs ys) :
    unchanged v0 xs ≤ unchanged w0 ys := by
  unfold unchanged
  exact Nat.add_le_add (Nat.mul_le_mul_right 128 h0)
    (sum_forall₂_le (fun j => 2 ^ (5 - j)) (zipIdx_forall₂_le 0 hxs))

theorem released_mono {xs ys : List Nat} (i : Nat)
    (hxs : List.Forall₂ (· ≤ ·) xs ys) :
    released xs i ≤ released ys i := by
  unfold released
  have haux :
      ∀ {ps qs : List (Nat × Nat)},
        List.Forall₂ (fun p q : Nat × Nat => p.1 ≤ q.1 ∧ p.2 = q.2) ps qs →
        (ps.map fun p => if i ≤ p.2 then p.1 * 2 ^ (6 - i) else 0).sum ≤
          (qs.map fun p => if i ≤ p.2 then p.1 * 2 ^ (6 - i) else 0).sum
    | [], [], .nil => Nat.le_refl 0
    | _ :: _, _ :: _, .cons ⟨hle, heq⟩ htl => by
        simp only [List.map_cons, List.sum_cons, heq]
        apply Nat.add_le_add _ (haux htl)
        split
        · exact Nat.mul_le_mul_right _ hle
        · exact Nat.le_refl 0
  exact haux (zipIdx_forall₂_le 0 hxs)

theorem compulsory_mono {xs ys : List Nat} (i : Nat)
    (hxs : List.Forall₂ (· ≤ ·) xs ys) :
    compulsory xs i ≤ compulsory ys i := by
  unfold compulsory
  exact Nat.mul_le_mul_right _ (getD_forall₂_le i hxs)

def RowLe (r1 r2 : List Nat) : Prop :=
  ∀ d, r1.getD d 0 ≤ r2.getD d 0

def MixLe (m1 m2 : List (List Nat)) : Prop :=
  List.Forall₂ RowLe m1 m2

theorem rowLe_of_forall₂ {r1 r2 : List Nat} (h : List.Forall₂ (· ≤ ·) r1 r2) :
    RowLe r1 r2 :=
  fun d => getD_forall₂_le d h

theorem forall₂_map_range_le (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    List.Forall₂ (· ≤ ·) ((List.range n).map f) ((List.range n).map g) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi1 _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_range]
  exact h i (by simpa using hi1)

theorem wmix_mono {v w m1 : List Nat}
    (hvw : List.Forall₂ (· ≤ ·) v w) (hm1 : wmix v = some m1) :
    ∃ m2, wmix w = some m2 ∧ RowLe m1 m2 := by
  cases hvw with
  | nil => simp [wmix] at hm1
  | @cons v0 w0 xs ys h0 hxs =>
      have hlen_eq : xs.length = ys.length := hxs.length_eq
      have hlen1 : xs.length ≤ 6 := by
        by_cases h : xs.length ≤ 6
        · exact h
        · simp [wmix, h] at hm1
      have hlen2 : ys.length ≤ 6 := hlen_eq ▸ hlen1
      rw [exact_mix v0 xs hlen1, Option.some.injEq] at hm1
      subst hm1
      refine ⟨_, exact_mix w0 ys hlen2, rowLe_of_forall₂ ?_⟩
      refine .cons (unchanged_mono h0 hxs) (List.Forall₂.append ?_ ?_)
      · exact forall₂_map_range_le 6 fun i _ => released_mono i hxs
      · exact forall₂_map_range_le 6 fun i _ => compulsory_mono i hxs

theorem vmax_getD :
    ∀ (a b : List Nat) (d : Nat),
      (vmax a b).getD d 0 = max (a.getD d 0) (b.getD d 0)
  | [], [], _ => by simp [vmax]
  | [], _ :: _, 0 => by simp [vmax]
  | [], _ :: _, _ + 1 => by simp [vmax]
  | _ :: _, [], 0 => by simp [vmax]
  | _ :: _, [], _ + 1 => by simp [vmax]
  | _ :: _, _ :: _, 0 => by simp [vmax]
  | _ :: xs, _ :: ys, d + 1 => vmax_getD xs ys d

theorem vmax_mono {a1 a2 b1 b2 : List Nat}
    (ha : RowLe a1 a2) (hb : RowLe b1 b2) :
    RowLe (vmax a1 b1) (vmax a2 b2) := by
  intro d
  rw [vmax_getD, vmax_getD]
  exact max_le_max (ha d) (hb d)

theorem foldl_vmax_mono :
    ∀ {xs ys : List (List Nat)} {a b : List Nat},
      RowLe a b → MixLe xs ys → RowLe (xs.foldl vmax a) (ys.foldl vmax b)
  | [], [], _, _, hab, .nil => hab
  | _ :: _, _ :: _, _, _, hab, .cons hxy htl =>
      foldl_vmax_mono (vmax_mono hab hxy) htl

private theorem mapM_step_mono {α : Type} (g1 g2 : α → Option (List Nat))
    (idxs : List α)
    (hstep : ∀ x ∈ idxs, ∀ m1, g1 x = some m1 → ∃ m2, g2 x = some m2 ∧ RowLe m1 m2) :
    ∀ {ms1 : List (List Nat)}, idxs.mapM g1 = some ms1 →
      ∃ ms2, idxs.mapM g2 = some ms2 ∧ MixLe ms1 ms2 := by
  induction idxs with
  | nil =>
      intro ms1 h
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, .nil⟩
  | cons x xs ih =>
      intro ms1 h
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases hx : g1 x with
      | none => simp [hx] at h
      | some m1 =>
          rw [hx] at h
          dsimp only [] at h
          cases hxs : xs.mapM g1 with
          | none => simp [hxs] at h
          | some ms1' =>
              rw [hxs, pure, Option.some.injEq] at h
              subst h
              obtain ⟨m2, hm2, hle⟩ := hstep x (List.mem_cons_self ..) m1 hx
              obtain ⟨ms2, hms2, hmle⟩ :=
                ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) hxs
              exact ⟨m2 :: ms2, by simp [List.mapM_cons, hm2, hms2], .cons hle hmle⟩

theorem firstTerms_mono {rows1 rows2 : List (Nat × List Nat)}
    {F : Front} {cap k n : Nat} {t1 : List (List Nat)}
    (hrows : ∀ c ≤ max k n, ∀ v1, upper rows1 (F.rate c cap) = some v1 →
      ∃ v2, upper rows2 (F.rate c cap) = some v2 ∧ List.Forall₂ (· ≤ ·) v1 v2)
    (ht1 : firstTerms rows1 F cap k n = some t1) :
    ∃ t2, firstTerms rows2 F cap k n = some t2 ∧ MixLe t1 t2 := by
  have hmix : ∀ c ≤ max k n, ∀ m1, mixAt rows1 F cap c = some m1 →
      ∃ m2, mixAt rows2 F cap c = some m2 ∧ RowLe m1 m2 := by
    intro c hc m1 hm1
    unfold mixAt at hm1 ⊢
    cases hu1 : upper rows1 (F.rate c cap) with
    | none => simp [hu1] at hm1
    | some v1 =>
        rw [hu1] at hm1
        obtain ⟨v2, hu2, hv12⟩ := hrows c hc v1 hu1
        rw [hu2]
        exact wmix_mono hv12 hm1
  unfold firstTerms at ht1 ⊢
  cases hv1 : (List.range k).mapM (mixAt rows1 F cap) with
  | none => simp [hv1] at ht1
  | some v1 =>
      rw [hv1] at ht1
      obtain ⟨v2, hv2, hv12⟩ := mapM_step_mono (mixAt rows1 F cap) (mixAt rows2 F cap)
        (List.range k) (fun i hi => by have := List.mem_range.mp hi; exact hmix i (by omega)) hv1
      rw [hv2]
      by_cases hkn : k ≤ n
      · simp only [bind, Option.bind, if_pos hkn] at ht1 ⊢
        cases hw1 : (List.range (n + 1 - k)).mapM (fun i => mixAt rows1 F cap (k + i)) with
        | none => simp [hw1] at ht1
        | some w1 =>
            rw [hw1] at ht1
            dsimp only [] at ht1
            obtain ⟨w2, hw2, hw12⟩ := mapM_step_mono
              (fun i => mixAt rows1 F cap (k + i))
              (fun i => mixAt rows2 F cap (k + i))
              (List.range (n + 1 - k))
              (fun i hi => by have := List.mem_range.mp hi; exact hmix (k + i) (by omega)) hw1
            rw [hw2]
            dsimp only []
            cases hw12 with
            | nil =>
                simp only [pure, Option.some.injEq] at ht1
                subst ht1
                exact ⟨v2, rfl, hv12⟩
            | @cons x1 x2 xs1 xs2 hx hxs =>
                simp only [pure, Option.some.injEq] at ht1
                subst ht1
                exact ⟨v2 ++ [xs2.foldl vmax x2], rfl,
                  hv12.append (.cons (foldl_vmax_mono hx hxs) .nil)⟩
      · simp only [bind, Option.bind, if_neg hkn, pure, Option.some.injEq] at ht1 ⊢
        subst ht1
        exact ⟨v2, rfl, hv12⟩

theorem sieveTable_upper_mono (q b : Nat) (m : Menu) (u : Nat → List Nat)
    (hu : ∀ r, m.front.rate (before b) m.cap ≤ r → r ≤ m.front.rate 0 m.cap →
      List.Forall₂ (· ≤ ·) (upperRef q r m.first m.triple m.K) (u r)) :
    ∃ tab2,
      firstTerms (keysFor m.front m.cap (before b) u)
        m.front m.cap (centers b) (before b) = some tab2 ∧
      MixLe (sieveTable q b m) tab2 := by
  have hcb : centers b ≤ before b := by
    unfold centers before
    split_ifs <;> omega
  have hmax : max (centers b) (before b) = before b := Nat.max_eq_right hcb
  refine firstTerms_mono ?_ (sieveTable_eq q b m)
  rw [hmax]
  intro c hc v1 hv1
  have hlo : m.front.rate (before b) m.cap ≤ m.front.rate c m.cap := by
    unfold Front.rate; omega
  have hhi : m.front.rate c m.cap ≤ m.front.rate 0 m.cap := by
    unfold Front.rate; omega
  unfold menuRows at hv1
  rw [keysLookup _ _ _ _ _ hlo hhi, Option.some.injEq] at hv1
  subst hv1
  exact ⟨u (m.front.rate c m.cap), keysLookup _ _ _ _ _ hlo hhi, hu _ hlo hhi⟩

/-! ### 2. Monotonicity of `BandValue.value` in `BlockIn` mixing rows -/

def PairLe (p q : Nat × Nat) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def VecLe (v w : Vec) : Prop := List.Forall₂ PairLe v w

def FlagsLe (V W : Flags) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ VecLe p.2 q.2) V W

def ExtraLe (E1 E2 : List (Nat × Vec)) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ VecLe p.2 q.2) E1 E2

def ChangesLe (Z1 Z2 : Changes) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ FlagsLe p.2 q.2) Z1 Z2

def FlagInLe (fi1 fi2 : FlagIn) : Prop :=
  fi1.f = fi2.f ∧ fi1.plain = fi2.plain ∧ fi1.locals = fi2.locals ∧ MixLe fi1.mix fi2.mix

def BlockInLe (B1 B2 : BlockIn) : Prop :=
  B1.first = B2.first ∧ List.Forall₂ FlagInLe B1.flags B2.flags

theorem pairLe_refl (p : Nat × Nat) : PairLe p p := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem vecLe_refl : ∀ (v : Vec), VecLe v v
  | [] => .nil
  | p :: ps => .cons (pairLe_refl p) (vecLe_refl ps)

theorem at0_mono :
    ∀ {v w : Vec} (h : Nat), VecLe v w → PairLe (at0 v h) (at0 w h)
  | [], [], _, .nil => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | _ :: _, _ :: _, 0, .cons hpq _ => hpq
  | _ :: _, _ :: _, h + 1, .cons _ htl => at0_mono h htl

theorem cdiv_val_mono {a b : Nat} (d : Nat) (h : a ≤ b) :
    Uniform2752InteriorBandValue.cdiv a d ≤ Uniform2752InteriorBandValue.cdiv b d := by
  unfold Uniform2752InteriorBandValue.cdiv
  exact Nat.div_le_div_right (by omega)

theorem rounded_mono (den : Nat) :
    ∀ {v w : Vec}, VecLe v w → VecLe (rounded den v) (rounded den w)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hpq htl =>
      .cons ⟨cdiv_val_mono den hpq.1, cdiv_val_mono den hpq.2⟩ (rounded_mono den htl)

private theorem advRow_aux {l1 l2 r1 r2 : Vec}
    (hl : VecLe l1 l2) (hr : VecLe r1 r2) :
    ∀ (row : List Entry) {a1 a2 : Nat × Nat}, PairLe a1 a2 →
      PairLe
        (row.foldl
          (fun acc e =>
            let l := at0 l1 e.h
            let r := at0 r1 e.h
            let new := e.x * l.1 + e.y * r.1 + e.z * max l.1 r.1
            (acc.1 + e.a * l.1 + e.b * r.1 + e.t * max l.1 r.1 + new,
             acc.2 + e.a * l.2 + e.b * r.2 + e.t * max l.2 r.2 + new))
          a1)
        (row.foldl
          (fun acc e =>
            let l := at0 l2 e.h
            let r := at0 r2 e.h
            let new := e.x * l.1 + e.y * r.1 + e.z * max l.1 r.1
            (acc.1 + e.a * l.1 + e.b * r.1 + e.t * max l.1 r.1 + new,
             acc.2 + e.a * l.2 + e.b * r.2 + e.t * max l.2 r.2 + new))
          a2)
  | [], _, _, hacc => hacc
  | e :: es, _, _, hacc => by
      simp only [List.foldl_cons]
      have hle := at0_mono e.h hl
      have hre := at0_mono e.h hr
      have hnew :
          e.x * (at0 l1 e.h).1 + e.y * (at0 r1 e.h).1 + e.z * max (at0 l1 e.h).1 (at0 r1 e.h).1 ≤
          e.x * (at0 l2 e.h).1 + e.y * (at0 r2 e.h).1 + e.z * max (at0 l2 e.h).1 (at0 r2 e.h).1 :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ hle.1) (Nat.mul_le_mul_left _ hre.1))
          (Nat.mul_le_mul_left _ (max_le_max hle.1 hre.1))
      apply advRow_aux hl hr es
      refine ⟨?_, ?_⟩
      · exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add hacc.1 (Nat.mul_le_mul_left _ hle.1))
              (Nat.mul_le_mul_left _ hre.1))
            (Nat.mul_le_mul_left _ (max_le_max hle.1 hre.1)))
          hnew
      · exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add hacc.2 (Nat.mul_le_mul_left _ hle.2))
              (Nat.mul_le_mul_left _ hre.2))
            (Nat.mul_le_mul_left _ (max_le_max hle.2 hre.2)))
          hnew

theorem advRow_mono {l1 l2 r1 r2 : Vec} (hl : VecLe l1 l2) (hr : VecLe r1 r2)
    (row : List Entry) : PairLe (advRow l1 r1 row) (advRow l2 r2 row) :=
  advRow_aux hl hr row ⟨Nat.le_refl 0, Nat.le_refl 0⟩

theorem lookup_getD_mono :
    ∀ {V W : Flags} (g : Nat) {d1 d2 : Vec},
      FlagsLe V W → VecLe d1 d2 →
      VecLe ((lookup V g).getD d1) ((lookup W g).getD d2)
  | [], [], _, _, _, .nil, hd => hd
  | _ :: _, _ :: _, g, _, _, .cons ⟨heq, hv⟩ htl, hd => by
      unfold lookup
      simp only [List.find?_cons, heq]
      cases (_ == g)
      · exact lookup_getD_mono g htl hd
      · exact hv

theorem advance_mono (op : Op) {V W : Flags} (hVW : FlagsLe V W) (f : Nat) :
    VecLe (advance op V f) (advance op W f) := by
  unfold advance
  have hl := lookup_getD_mono (2 * f % 8) hVW .nil
  have hr := lookup_getD_mono ((2 * f + 1) % 8) hVW hl
  induction op with
  | nil => exact .nil
  | cons row rows ih => exact .cons (advRow_mono hl hr row) ih

private theorem mixRow_aux (c : Nat) {m1 m2 : List Nat} (hm : RowLe m1 m2) :
    ∀ {E1 E2 : List (Nat × Vec)}, ExtraLe E1 E2 →
      ∀ {a1 a2 : Nat × Nat}, PairLe a1 a2 →
        PairLe
          (E1.foldl (fun acc dv =>
            let p := at0 dv.2 c
            let w := m1.getD dv.1 0
            (acc.1 + p.1 * w, acc.2 + p.2 * w)) a1)
          (E2.foldl (fun acc dv =>
            let p := at0 dv.2 c
            let w := m2.getD dv.1 0
            (acc.1 + p.1 * w, acc.2 + p.2 * w)) a2)
  | [], [], .nil, _, _, hacc => hacc
  | _ :: _, _ :: _, .cons ⟨heq, hv⟩ htl, _, _, hacc => by
      simp only [List.foldl_cons, heq]
      have hp := at0_mono c hv
      have hw := hm _
      exact mixRow_aux c hm htl
        ⟨Nat.add_le_add hacc.1 (Nat.mul_le_mul hp.1 hw),
         Nat.add_le_add hacc.2 (Nat.mul_le_mul hp.2 hw)⟩

theorem mixRow_mono {E1 E2 : List (Nat × Vec)} (hE : ExtraLe E1 E2)
    (c : Nat) {m1 m2 : List Nat} (hm : RowLe m1 m2) :
    PairLe (mixRow E1 c m1) (mixRow E2 c m2) :=
  mixRow_aux c hm hE ⟨Nat.le_refl 0, Nat.le_refl 0⟩

private theorem zipIdx_mix_mono {E1 E2 : List (Nat × Vec)} (hE : ExtraLe E1 E2) :
    ∀ {ms1 ms2 : List (List Nat)} (k : Nat), MixLe ms1 ms2 →
      VecLe
        ((ms1.zipIdx k).map fun p => mixRow E1 p.2 p.1)
        ((ms2.zipIdx k).map fun p => mixRow E2 p.2 p.1)
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, k, .cons hm htl =>
      .cons (mixRow_mono hE k hm) (zipIdx_mix_mono hE (k + 1) htl)

private theorem extra_changes_mono (op : Op) (f : Nat) :
    ∀ {Z1 Z2 : Changes}, ChangesLe Z1 Z2 →
      ExtraLe
        (Z1.map fun dz => (dz.1, advance op dz.2 f))
        (Z2.map fun dz => (dz.1, advance op dz.2 f))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨heq, hfl⟩ htl =>
      .cons ⟨heq, advance_mono op hfl f⟩ (extra_changes_mono op f htl)

private theorem extra_locals_mono {V W : Flags} (hVW : FlagsLe V W) (f : Nat) :
    ∀ (locs : List (Nat × Op)),
      ExtraLe
        (locs.map fun dop => (dop.1, advance dop.2 V f))
        (locs.map fun dop => (dop.1, advance dop.2 W f))
  | [] => .nil
  | _ :: ls => .cons ⟨rfl, advance_mono _ hVW f⟩ (extra_locals_mono hVW f ls)

private theorem extra_rounded_mono (den : Nat) :
    ∀ {E1 E2 : List (Nat × Vec)}, ExtraLe E1 E2 →
      ExtraLe
        (E1.map fun dv => (dv.1, rounded den dv.2))
        (E2.map fun dv => (dv.1, rounded den dv.2))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨heq, hv⟩ htl =>
      .cons ⟨heq, rounded_mono den hv⟩ (extra_rounded_mono den htl)

theorem flagStep_mono (den front : Nat) {V1 V2 : Flags} {Z1 Z2 : Changes}
    (first : Bool) {fi1 fi2 : FlagIn}
    (hV : FlagsLe V1 V2) (hZ : ChangesLe Z1 Z2) (hfi : FlagInLe fi1 fi2) :
    VecLe (flagStep den front V1 Z1 first fi1).1 (flagStep den front V2 Z2 first fi2).1 ∧
      ExtraLe (flagStep den front V1 Z1 first fi1).2 (flagStep den front V2 Z2 first fi2).2 := by
  rcases hfi with ⟨hf, hp, hl, hmix⟩
  unfold flagStep
  rw [hf, hp, hl]
  have ha := advance_mono fi2.plain hV fi2.f
  have hex : ExtraLe
      (Z1.map (fun dz => (dz.1, advance fi2.plain dz.2 fi2.f)) ++
        fi2.locals.map (fun dop => (dop.1, advance dop.2 V1 fi2.f)))
      (Z2.map (fun dz => (dz.1, advance fi2.plain dz.2 fi2.f)) ++
        fi2.locals.map (fun dop => (dop.1, advance dop.2 V2 fi2.f))) :=
    (extra_changes_mono fi2.plain fi2.f hZ).append (extra_locals_mono hV fi2.f fi2.locals)
  cases first
  · exact ⟨rounded_mono den ha, extra_rounded_mono den hex⟩
  · exact ⟨rounded_mono (den * front) (zipIdx_mix_mono (.cons ⟨rfl, ha⟩ hex) 0 hmix), .nil⟩

private theorem changes_find_isSome (d : Nat) :
    ∀ {Z1 Z2 : Changes}, ChangesLe Z1 Z2 →
      (Z1.find? (fun p => p.1 == d)).isSome = (Z2.find? (fun p => p.1 == d)).isSome
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨heq, _⟩ htl => by
      simp only [List.find?_cons, heq]
      cases (_ == d)
      · exact changes_find_isSome d htl
      · rfl

private theorem changes_map_append (d f : Nat) {v1 v2 : Vec} (hv : VecLe v1 v2) :
    ∀ {Z1 Z2 : Changes}, ChangesLe Z1 Z2 →
      ChangesLe
        (Z1.map fun p => if p.1 == d then (p.1, p.2 ++ [(f, v1)]) else p)
        (Z2.map fun p => if p.1 == d then (p.1, p.2 ++ [(f, v2)]) else p)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨heq, hfl⟩ htl => by
      simp only [List.map_cons, heq]
      by_cases hd : (_ == d) = true
      · simp only [hd, if_true]
        exact .cons ⟨rfl, hfl.append (.cons ⟨rfl, hv⟩ .nil)⟩ (changes_map_append d f hv htl)
      · simp only [hd, Bool.false_eq_true, if_false]
        exact .cons ⟨heq, hfl⟩ (changes_map_append d f hv htl)

theorem addChange_mono {Z1 Z2 : Changes} (hZ : ChangesLe Z1 Z2)
    (d f : Nat) {v1 v2 : Vec} (hv : VecLe v1 v2) :
    ChangesLe (addChange Z1 d f v1) (addChange Z2 d f v2) := by
  unfold addChange
  have hfind := changes_find_isSome d hZ
  cases hf1 : Z1.find? (fun p => p.1 == d) <;> cases hf2 : Z2.find? (fun p => p.1 == d)
  · exact hZ.append (.cons ⟨rfl, .cons ⟨rfl, hv⟩ .nil⟩ .nil)
  · rw [hf1, hf2] at hfind; simp at hfind
  · rw [hf1, hf2] at hfind; simp at hfind
  · exact changes_map_append d f hv hZ

private theorem foldl_addChange_mono (f : Nat) :
    ∀ {E1 E2 : List (Nat × Vec)} {Z1 Z2 : Changes},
      ExtraLe E1 E2 → ChangesLe Z1 Z2 →
      ChangesLe
        (E1.foldl (fun Z dv => addChange Z dv.1 f dv.2) Z1)
        (E2.foldl (fun Z dv => addChange Z dv.1 f dv.2) Z2)
  | [], [], _, _, .nil, hZ => hZ
  | _ :: _, _ :: _, _, _, .cons ⟨heq, hv⟩ htl, hZ => by
      simp only [List.foldl_cons, heq]
      exact foldl_addChange_mono f htl (addChange_mono hZ _ f hv)

theorem blockStep_mono (den front : Nat)
    {st1 st2 : Flags × Changes} {B1 B2 : BlockIn}
    (hV : FlagsLe st1.1 st2.1) (hZ : ChangesLe st1.2 st2.2) (hB : BlockInLe B1 B2) :
    FlagsLe (blockStep den front st1 B1).1 (blockStep den front st2 B2).1 ∧
      ChangesLe (blockStep den front st1 B1).2 (blockStep den front st2 B2).2 := by
  rcases hB with ⟨hfirst, hflags⟩
  unfold blockStep
  rw [hfirst]
  have haux :
      ∀ {fs1 fs2 : List FlagIn} {acc1 acc2 : Flags × Changes},
        List.Forall₂ FlagInLe fs1 fs2 →
        FlagsLe acc1.1 acc2.1 → ChangesLe acc1.2 acc2.2 →
        FlagsLe
          (fs1.foldl (fun acc fi =>
            let r := flagStep den front st1.1 st1.2 B2.first fi
            (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2)) acc1).1
          (fs2.foldl (fun acc fi =>
            let r := flagStep den front st2.1 st2.2 B2.first fi
            (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2)) acc2).1 ∧
        ChangesLe
          (fs1.foldl (fun acc fi =>
            let r := flagStep den front st1.1 st1.2 B2.first fi
            (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2)) acc1).2
          (fs2.foldl (fun acc fi =>
            let r := flagStep den front st2.1 st2.2 B2.first fi
            (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2)) acc2).2
    | [], [], _, _, .nil, haV, haZ => ⟨haV, haZ⟩
    | fi1 :: _, fi2 :: _, _, _, .cons hfi htl, haV, haZ => by
        simp only [List.foldl_cons]
        obtain ⟨hr1, hr2⟩ := flagStep_mono den front B2.first hV hZ hfi
        have hfeq : fi1.f = fi2.f := hfi.1
        rw [hfeq]
        exact haux htl (haV.append (.cons ⟨rfl, hr1⟩ .nil)) (foldl_addChange_mono fi2.f hr2 haZ)
  exact haux hflags .nil .nil

private theorem foldl_blockStep_mono (den front : Nat) :
    ∀ {bs1 bs2 : List BlockIn} {st1 st2 : Flags × Changes},
      List.Forall₂ BlockInLe bs1 bs2 →
      FlagsLe st1.1 st2.1 → ChangesLe st1.2 st2.2 →
      FlagsLe (bs1.foldl (blockStep den front) st1).1 (bs2.foldl (blockStep den front) st2).1 ∧
        ChangesLe (bs1.foldl (blockStep den front) st1).2 (bs2.foldl (blockStep den front) st2).2
  | [], [], _, _, .nil, hV, hZ => ⟨hV, hZ⟩
  | _ :: _, _ :: _, _, _, .cons hB htl, hV, hZ => by
      simp only [List.foldl_cons]
      obtain ⟨hV', hZ'⟩ := blockStep_mono den front hV hZ hB
      exact foldl_blockStep_mono den front htl hV' hZ'

private theorem changes_isEmpty_eq :
    ∀ {Z1 Z2 : Changes}, ChangesLe Z1 Z2 → Z1.isEmpty = Z2.isEmpty
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ _ => rfl

private theorem zip_dot_mono :
    ∀ (init : List Nat) {v1 v2 : Vec}, VecLe v1 v2 →
      ∀ {s1 s2 : Nat}, s1 ≤ s2 →
        (init.zip v1).foldl (fun s p => s + p.1 * p.2.2) s1 ≤
        (init.zip v2).foldl (fun s p => s + p.1 * p.2.2) s2
  | [], _, _, _, _, _, hs => by simpa using hs
  | _ :: _, [], [], .nil, _, _, hs => by simpa using hs
  | x :: xs, _ :: _, _ :: _, .cons hpq htl, _, _, hs => by
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact zip_dot_mono xs htl (Nat.add_le_add hs (Nat.mul_le_mul_left x hpq.2))

theorem value_mono (den front : Nat) {T0_1 T0_2 T4_1 T4_2 : Vec}
    {blocks1 blocks2 : List BlockIn} (initial : List Nat) {y2 : Nat}
    (hT0 : VecLe T0_1 T0_2) (hT4 : VecLe T4_1 T4_2)
    (hB : List.Forall₂ BlockInLe blocks1 blocks2)
    (hy2 : value den front T0_2 T4_2 blocks2 initial = some y2) :
    ∃ y1, value den front T0_1 T4_1 blocks1 initial = some y1 ∧ y1 ≤ y2 := by
  unfold value at hy2 ⊢
  have hinitV : FlagsLe [(0, T0_1), (4, T4_1)] [(0, T0_2), (4, T4_2)] :=
    .cons ⟨rfl, hT0⟩ (.cons ⟨rfl, hT4⟩ .nil)
  obtain ⟨hV, hZ⟩ := foldl_blockStep_mono den front hB hinitV .nil
  have hemp := changes_isEmpty_eq hZ
  cases h2 : (blocks2.foldl (blockStep den front) ([(0, T0_2), (4, T4_2)], [])).2.isEmpty
  · simp [h2] at hy2
  · rw [h2] at hemp
    simp only [h2, hemp, if_true, Option.some.injEq] at hy2 ⊢
    subst hy2
    refine ⟨_, rfl, ?_⟩
    exact zip_dot_mono initial (lookup_getD_mono 0 hV .nil) (Nat.le_refl 0)

theorem toBlock_mono (K : Uniform2752InteriorBandMatrix.Consts)
    {B1 B2 : Uniform2752InteriorBandMatrix.BlockSrc}
    (hfirst : B1.first = B2.first)
    (hflags : List.Forall₂ (fun F1 F2 : Uniform2752InteriorBandMatrix.FlagSrc =>
      F1.f = F2.f ∧ F1.plain = F2.plain ∧ F1.locals = F2.locals ∧ MixLe F1.mix F2.mix)
      B1.flags B2.flags) :
    BlockInLe (Uniform2752InteriorBandMatrix.toBlock K B1)
      (Uniform2752InteriorBandMatrix.toBlock K B2) := by
  refine ⟨hfirst, ?_⟩
  unfold Uniform2752InteriorBandMatrix.toBlock
  dsimp only []
  clear hfirst
  induction hflags with
  | nil => exact .nil
  | @cons F1 F2 fs1 fs2 hF htl ih =>
      rcases hF with ⟨hf, hp, hl, hm⟩
      simp only [List.map_cons]
      exact .cons ⟨hf, by rw [hp], by rw [hl], hm⟩ ih

#print axioms wmix_mono
#print axioms firstTerms_mono
#print axioms sieveTable_upper_mono
#print axioms value_mono
#print axioms toBlock_mono

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
