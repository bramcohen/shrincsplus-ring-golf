import Uniform2753SidesData

/-! # Compact zero-table DP replacing `Uniform2753SidesG01..G28` (C1)

Computes each side's `2047`-row prefix table directly as `Array (Array ℕ)` via
`buildRowsUpTo`, wraps it into a balanced depth-11 `Trie` (`buildTrie`), proves
`buildTrie_good : s.Good (buildTrie s)` structurally with zero `decide +kernel`, and
identifies `costNat g (buildTrie _) (buildTrie _) = fastCostNat g` on the flat arrays.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-- Array-backed value lookup matching `Spec.val` on `buildTrie`. -/
def valArr (s : Spec) (rows : Array (Array ℕ)) (i c : ℕ) : ℕ :=
  if i = 0 then 2 ^ K
  else if c ≤ s.a i then 0
  else
    let pref := (rows.getD i #[]).getD (c - s.a i - 1) 0
    (s.n i * pref + (2 ^ M - 1)) / 2 ^ M

/-- Build row `r` of length `rem` starting at index `i` with running prefix `prev`. -/
def buildRowList (s : Spec) (rows : Array (Array ℕ)) (r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, i, prev =>
    let x := prev + valArr s rows i (s.a r)
    x :: buildRowList s rows r rem (i + 1) x

/-- Bottom-up row array for `0..n` (`rows[0] = #[]`, `rows[r]` = prefix sums for `r`). -/
def buildRowsUpTo (s : Spec) : ℕ → Array (Array ℕ)
  | 0 => #[#[]]
  | r + 1 =>
    let prev := buildRowsUpTo s r
    let a := s.a (r + 1)
    let row := (buildRowList s prev (r + 1) (r + 1 - a) a 0).toArray
    prev.push row

def buildRows (s : Spec) : Array (Array ℕ) := buildRowsUpTo s 2047

/-- Balanced depth-`d` binary trie over `rows` matching `Trie.find d k` for `k < 2^d`. -/
def buildNode (rows : Array (Array ℕ)) : ℕ → ℕ → ℕ → Trie
  | 0, base, _ => .leaf (rows.getD base #[]).toList
  | d + 1, base, bit =>
    .node (buildNode rows d base (2 * bit)) (buildNode rows d (base + bit) (2 * bit))

def toTrie (rows : Array (Array ℕ)) : Trie := buildNode rows 11 0 1

def buildTrie (s : Spec) : Trie := toTrie (buildRows s)

private theorem buildNode_find (rows : Array (Array ℕ)) :
    ∀ d base bit k, k < 2 ^ d →
      (buildNode rows d base bit).find d k = (rows.getD (base + bit * k) #[]).toList
  | 0, base, bit, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [buildNode, Trie.find]
  | d + 1, base, bit, k, hk => by
    simp only [buildNode, Trie.find]
    by_cases hpar : k % 2 = 0
    · rw [if_pos hpar, buildNode_find rows d base (2 * bit) (k / 2) (by omega)]
      have hk2 : 2 * (k / 2) = k := by omega
      congr 2
      rw [Nat.mul_comm 2 bit, Nat.mul_assoc, hk2]
    · rw [if_neg hpar, buildNode_find rows d (base + bit) (2 * bit) (k / 2) (by omega)]
      have hk2 : 2 * (k / 2) + 1 = k := by omega
      congr 2
      rw [Nat.mul_comm 2 bit, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm bit, ← Nat.mul_add_one, hk2]

theorem toTrie_row (rows : Array (Array ℕ)) {r : ℕ} (hr : r < 2048) :
    (toTrie rows).row r = (rows.getD r #[]).toList := by
  simpa [toTrie, Trie.row] using buildNode_find rows 11 0 1 r hr

private theorem array_getD_eq_list_getD (a : Array ℕ) (idx : ℕ) :
    a.getD idx 0 = a.toList.getD idx 0 := by
  cases a with
  | mk l =>
    by_cases h : idx < l.length <;> simp [Array.getD, List.getD, h]

theorem valArr_eq_spec_val (s : Spec) (rows : Array (Array ℕ)) {i c : ℕ} (hi : i < 2048) :
    valArr s rows i c = s.val (toTrie rows) i c := by
  unfold valArr Spec.val Spec.S
  by_cases h0 : i = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases hc : c ≤ s.a i
    · rw [if_pos hc, if_pos hc]
    · simp only [if_neg hc, toTrie_row rows hi, array_getD_eq_list_getD]

private theorem buildRowsUpTo_size (s : Spec) (n : ℕ) : (buildRowsUpTo s n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ r ih => simp [buildRowsUpTo, Array.size_push, ih]

private theorem array_getD_push_lt {α : Type} [Inhabited α] (arr : Array α) (x : α)
    {i : ℕ} (hi : i < arr.size) (d : α) :
    (arr.push x).getD i d = arr.getD i d := by
  simp [Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]

private theorem array_getD_push_eq {α : Type} [Inhabited α] (arr : Array α) (x : α) (d : α) :
    (arr.push x).getD arr.size d = x := by
  simp [Array.getD]

private theorem buildRowsUpTo_getD_le (s : Spec) {m n i : ℕ} (hi : i ≤ m) (hmn : m ≤ n) :
    (buildRowsUpTo s n).getD i #[] = (buildRowsUpTo s m).getD i #[] := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hlt : i < (buildRowsUpTo s k).size := by rw [buildRowsUpTo_size]; omega
      rw [buildRowsUpTo, array_getD_push_lt _ _ hlt, ih (by omega)]

private theorem buildRowsUpTo_at_succ (s : Spec) (k : ℕ) :
    ((buildRowsUpTo s (k + 1)).getD (k + 1) #[]).toList =
      buildRowList s (buildRowsUpTo s k) (k + 1) (k + 1 - s.a (k + 1)) (s.a (k + 1)) 0 := by
  have hsz : (buildRowsUpTo s k).size = k + 1 := buildRowsUpTo_size s k
  rw [buildRowsUpTo, ← hsz, array_getD_push_eq]

private theorem rowOK_buildRowList (s : Spec) (t : Trie) (rows : Array (Array ℕ)) (r : ℕ)
    (hval : ∀ i < r, valArr s rows i (s.a r) = s.val t i (s.a r)) :
    ∀ rem i prev, i + rem = r →
      s.rowOK t r (buildRowList s rows r rem i prev) i prev = true
  | 0, i, prev, hi => by
    simp only [buildRowList, Spec.rowOK, beq_iff_eq]
    omega
  | rem + 1, i, prev, hi => by
    simp only [buildRowList, Spec.rowOK, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hval i (by omega)], rowOK_buildRowList s t rows r hval rem (i + 1) _ (by omega)⟩

/-- Structural `Spec.Good` proof for `buildTrie s`: zero `sliceOK` kernel evaluation. -/
theorem buildTrie_good (s : Spec) (ha : ∀ r, 1 ≤ r → r ≤ 2047 → s.a r ≤ r) :
    s.Good (buildTrie s) := by
  intro r h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [buildTrie, toTrie_row (buildRows s) (by omega), buildRows,
    buildRowsUpTo_getD_le s (m := k + 1) (n := 2047) le_rfl (by omega),
    buildRowsUpTo_at_succ s k]
  apply rowOK_buildRowList s (buildTrie s) (buildRowsUpTo s k) (k + 1)
  · intro i hi
    have hget : (buildRowsUpTo s k).getD i #[] = (buildRows s).getD i #[] :=
      (buildRowsUpTo_getD_le s (m := k) (n := 2047) (by omega) (by omega)).symm
    have hveq : valArr s (buildRowsUpTo s k) i (s.a (k + 1)) =
        valArr s (buildRows s) i (s.a (k + 1)) := by
      unfold valArr
      rw [hget]
    rw [hveq, buildTrie, valArr_eq_spec_val s (buildRows s) (by omega)]
  · have := ha (k + 1) h1 h2
    omega

theorem spec_a_le (g gap r : ℕ) : (spec g gap).a r ≤ r := by
  unfold Spec.a spec
  dsimp only
  unfold lft
  omega

/-- Flat-array cost numerator matching `costNat g (buildTrie _) (buildTrie _)`. -/
def fastCostNat (g : ℕ) : ℕ :=
  let sL := spec g (g - 1)
  let sR := spec g g
  let rL := buildRows sL
  let rR := buildRows sR
  (List.range (2049 - g)).foldl (fun acc y =>
    acc + valArr sL rL y y * valArr sR rR (2048 - g - y) (2048 - g - y)) 0

private theorem foldl_congr {α β : Type} (l : List α) (init : β) (f₁ f₂ : β → α → β)
    (h : ∀ acc x, x ∈ l → f₁ acc x = f₂ acc x) :
    l.foldl f₁ init = l.foldl f₂ init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.mem_cons_self ..)]
    exact ih _ (fun acc x hx => h acc x (List.mem_cons_of_mem a hx))

theorem costNat_eq_fastCostNat (g : ℕ) (hg : 1 ≤ g) :
    costNat g (buildTrie (spec g (g - 1))) (buildTrie (spec g g)) = fastCostNat g := by
  unfold costNat fastCostNat buildTrie
  apply foldl_congr
  intro acc y hy
  have hylt : y < 2049 - g := List.mem_range.mp hy
  rw [← valArr_eq_spec_val (spec g (g - 1)) (buildRows (spec g (g - 1))) (by omega),
      ← valArr_eq_spec_val (spec g g) (buildRows (spec g g)) (by omega)]

/-- Exact price numerators over `2^(2K)` for `g = 1..28`. -/
def fastCostNum : ℕ → ℕ
  | 1 => 21532921513247108671347678726417173683695556846838531886104439137202270130290786272
  | 2 => 359847257360089041423450430881069160013550022531684032169983229104157078278232799298
  | 3 => 2868612975978471931382439345130792784675966517096204067255897611292422617390443039988
  | 4 => 18171234131333290196881517367509408098651673025221231325583603466108293155286556099688
  | 5 => 62224695763256148449836786711260265836637072375633445541459341454142038625578137554763
  | 6 => 205035681065174975402361405495870134436421302998529909719375375331306057773767727794953
  | 7 => 627773491731497119171650878291457221823047189885791984701536508782437346326227136658023
  | 8 => 2170372677316839471044960550546039542665078825698857003427844527491893498897566171997489
  | 9 => 4358756284763297690829947786627430917029260223708338013153680938275347081551935345136272
  | 10 => 10627967289755239335103700885907825199562774439013546272431958859416779482642020753046233
  | 11 => 23698809779359508043333693404305104633015165569787064628730414273172372297649737432659888
  | 12 => 54721867498246866506478335057453935227448376705143282042905415034704973231049987628929560
  | 13 => 106980349186740625871541120991320927572145419981111336576463565510414341313586178674720564
  | 14 => 229401156702165602584123446182613085246091706233076677775919499773489083239011686658278913
  | 15 => 463724110850132068208204007944820788814166828445771220035412442948601756605490578188047094
  | 16 => 1144741245211149223599748317996726889611769809775074393643102144544946257324959776106052800
  | 17 => 1978086036050467534500079024504692097963202787252026086363402536732004615266899938953651916
  | 18 => 4618140455711638658848705838015930935470812104950472865444583087984427891652424652725081372
  | 19 => 10140809234010387895799422785010594924878021513789563789596395047279377839439656794949921359
  | 20 => 26774759687450515720646812051609532708061163210004998735445679902092002111229404309718992748
  | 21 => 67650001487432129400603190064755621878170372534203448181531294808755498728715574359834808879
  | 22 => 214180989952050467117340892600780927597864695481778467087954674890832175172717961758714412615
  | 23 => 649142055673713693424306944944552769514432127639778489263565630807324550979285345375432207806
  | 24 => 2285648720384423608116611483133981452960379453944026387229984302778635468380187002775082775814
  | 25 => 7129966931525071147467181299852265192864853556109845982214840251859478698892314306649409182945
  | 26 => 26063772456836907016322780619279834583606319856334754171575830776122995119576938516829987435614
  | 27 => 80334325296338005184960247274779075422989245824395393608323402924394749597294989982280395585331
  | 28 => 276794218923087394496313130999322713313899279772338049428078626673667110646655146299229269349649
  | _ => 0

private theorem rowOK_unique (s : Spec) (t₁ t₂ : Trie) (r : ℕ)
    (hval : ∀ i, i < r → s.val t₁ i (s.a r) = s.val t₂ i (s.a r)) :
    ∀ (L₁ L₂ : List ℕ) (i prev : ℕ),
      s.rowOK t₁ r L₁ i prev = true →
      s.rowOK t₂ r L₂ i prev = true →
      L₁ = L₂
  | [], [], _, _, _, _ => rfl
  | [], x :: xs, i, prev, h1, h2 => by
    have e1 := (s.walk t₁ r [] i prev h1).1
    have e2 := (s.walk t₂ r (x :: xs) i prev h2).1
    simp only [List.length_nil, List.length_cons] at e1 e2; omega
  | x :: xs, [], i, prev, h1, h2 => by
    have e1 := (s.walk t₁ r (x :: xs) i prev h1).1
    have e2 := (s.walk t₂ r [] i prev h2).1
    simp only [List.length_nil, List.length_cons] at e1 e2; omega
  | x₁ :: xs₁, x₂ :: xs₂, i, prev, h1, h2 => by
    have hlt : i < r := by
      have e1 := (s.walk t₁ r (x₁ :: xs₁) i prev h1).1
      simp only [List.length_cons] at e1; omega
    simp only [Spec.rowOK, Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hx : x₁ = x₂ := by rw [h1.1, h2.1, hval i hlt]
    subst hx
    exact congrArg (x₁ :: ·) (rowOK_unique s t₁ t₂ r hval xs₁ xs₂ (i + 1) x₁ h1.2 h2.2)

theorem good_row_eq (s : Spec) {t₁ t₂ : Trie} (h1 : s.Good t₁) (h2 : s.Good t₂) :
    ∀ r, 1 ≤ r → r ≤ 2047 → t₁.row r = t₂.row r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hr2
    refine rowOK_unique s t₁ t₂ r (fun i hi => ?_) _ _ (s.a r) 0 (h1 r hr1 hr2) (h2 r hr1 hr2)
    unfold Spec.val Spec.S
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0]
    · rw [if_neg hi0, if_neg hi0]
      by_cases hc : s.a r ≤ s.a i
      · rw [if_pos hc, if_pos hc]
      · simp only [if_neg hc]; rw [ih i hi (by omega) (by omega)]

theorem good_val_eq (s : Spec) {t₁ t₂ : Trie} (h1 : s.Good t₁) (h2 : s.Good t₂)
    {i c : ℕ} (hi : i ≤ 2047) :
    s.val t₁ i c = s.val t₂ i c := by
  unfold Spec.val Spec.S
  by_cases hi0 : i = 0
  · rw [if_pos hi0, if_pos hi0]
  · rw [if_neg hi0, if_neg hi0]
    by_cases hc : c ≤ s.a i
    · rw [if_pos hc, if_pos hc]
    · simp only [if_neg hc]; rw [good_row_eq s h1 h2 i (by omega) hi]

theorem costNat_eq_of_good (g : ℕ) (hg : 1 ≤ g) {tL0 tR0 tL tR : Trie}
    (hL0 : (spec g (g - 1)).Good tL0) (hR0 : (spec g g).Good tR0)
    (hL : (spec g (g - 1)).Good tL) (hR : (spec g g).Good tR) :
    costNat g tL0 tR0 = costNat g tL tR := by
  unfold costNat
  apply foldl_congr
  intro acc y hy
  have hylt : y < 2049 - g := List.mem_range.mp hy
  rw [good_val_eq (spec g (g - 1)) hL0 hL (by omega),
      good_val_eq (spec g g) hR0 hR (by omega)]

theorem fastCostNat_eq_of_good (g : ℕ) (hg : 1 ≤ g) {tL tR : Trie}
    (hL : (spec g (g - 1)).Good tL) (hR : (spec g g).Good tR)
    (hC : costNat g tL tR = fastCostNum g) :
    fastCostNat g = fastCostNum g :=
  (costNat_eq_fastCostNat g hg).symm.trans
    ((costNat_eq_of_good g hg
      (buildTrie_good _ fun r _ _ => spec_a_le g (g - 1) r)
      (buildTrie_good _ fun r _ _ => spec_a_le g g r) hL hR).trans hC)

theorem good_of_slices16 (s : Spec) (t : Trie)
    (h0 : s.sliceOK t 1 128 = true) (h1 : s.sliceOK t 128 256 = true)
    (h2 : s.sliceOK t 256 384 = true) (h3 : s.sliceOK t 384 512 = true)
    (h4 : s.sliceOK t 512 640 = true) (h5 : s.sliceOK t 640 768 = true)
    (h6 : s.sliceOK t 768 896 = true) (h7 : s.sliceOK t 896 1024 = true)
    (h8 : s.sliceOK t 1024 1152 = true) (h9 : s.sliceOK t 1152 1280 = true)
    (h10 : s.sliceOK t 1280 1408 = true) (h11 : s.sliceOK t 1408 1536 = true)
    (h12 : s.sliceOK t 1536 1664 = true) (h13 : s.sliceOK t 1664 1792 = true)
    (h14 : s.sliceOK t 1792 1920 = true) (h15 : s.sliceOK t 1920 2048 = true) :
    s.Good t := by
  intro r hr1 hr2
  by_cases c0 : r < 128; · exact s.sliceRow t h0 (by omega) c0
  by_cases c1 : r < 256; · exact s.sliceRow t h1 (by omega) c1
  by_cases c2 : r < 384; · exact s.sliceRow t h2 (by omega) c2
  by_cases c3 : r < 512; · exact s.sliceRow t h3 (by omega) c3
  by_cases c4 : r < 640; · exact s.sliceRow t h4 (by omega) c4
  by_cases c5 : r < 768; · exact s.sliceRow t h5 (by omega) c5
  by_cases c6 : r < 896; · exact s.sliceRow t h6 (by omega) c6
  by_cases c7 : r < 1024; · exact s.sliceRow t h7 (by omega) c7
  by_cases c8 : r < 1152; · exact s.sliceRow t h8 (by omega) c8
  by_cases c9 : r < 1280; · exact s.sliceRow t h9 (by omega) c9
  by_cases c10 : r < 1408; · exact s.sliceRow t h10 (by omega) c10
  by_cases c11 : r < 1536; · exact s.sliceRow t h11 (by omega) c11
  by_cases c12 : r < 1664; · exact s.sliceRow t h12 (by omega) c12
  by_cases c13 : r < 1792; · exact s.sliceRow t h13 (by omega) c13
  by_cases c14 : r < 1920; · exact s.sliceRow t h14 (by omega) c14
  exact s.sliceRow t h15 (by omega) (by omega)

#print axioms fastCostNat_eq_of_good
#print axioms buildTrie_good
#print axioms costNat_eq_fastCostNat
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
