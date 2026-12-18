import Uniform2754ChainOrderedProofNativeMoments
import Uniform2754ChainOrderedProofNativeLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census.Moments
def data44 (d a r : ℕ) : ℕ :=
  match d,a,r with
  | 3,0,0 => 0x11202f3e4d5c6b7a8a
  | 3,0,1 => 0x3fed8e1fa21579cf155
  | 3,0,2 => 0x414b696fc854f7920637
  | 3,0,3 => 0x306e3ba4c496f01ce27eb
  | 3,0,4 => 0x4b6c64021d395c0c52b95
  | 3,1,0 => 0x2441fca844d250c0208
  | 3,1,1 => 0x18e5a3c6e9df7a8dec69
  | 3,1,2 => 0xe7e4d03c229a1359923e
  | 3,1,3 => 0x1a6ee8119d607ecac59f4
  | 3,2,0 => 0x74e20432e697bed450b
  | 3,2,1 => 0x3a399ed227b276686e60
  | 3,2,2 => 0x73db5b8b93b534586bbc
  | 3,3,0 => 0xcd919dd3cf0173c52b8
  | 3,3,1 => 0x1ad5cc02f175cb8bac82
  | 3,4,0 => 0x58f4d75ea81ebb030a8
  | _,_,_ => 0

def chart44 (d a r : ℕ) := if 4 < a+r then 0 else data44 d a r

theorem values44d3 : Census.Moments.first 43 3=18 ∧
    Census.Moments.second 43 3=30 := by decide +kernel
theorem exact44d3 (a r : ℕ) (h : a+r≤4) :
    chart44 3 a r=Census.Packed.price (2^72) 43 3 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values44d3.1,values44d3.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart44 3 x y=
      ⌈((2^72:ℕ):ℚ)*(18*Census.Moments.due 43 x y+30*Census.Moments.due 43 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem audit44 : Audited 43 chart44 := by
  intro j hj a r _
  by_cases h : 4<a+r
  · rw [chart44,if_pos h]
    simp [Census.Packed.price,Census.cut4 43 j a r (by decide) h]
  have len : j ∈ Icc 3 3 := hj
  obtain ⟨l,u⟩ := mem_Icc.mp len
  interval_cases j
  · exact exact44d3 _ _ (by omega)
#print axioms audit44
def data43 (d a r : ℕ) : ℕ :=
  match d,a,r with
  | 3,0,0 => 0x890179f26ae35bd45
  | 3,0,1 => 0x1ff6c70fd10abce78ab
  | 3,0,2 => 0x20f64946a3503e5ea1fa
  | 3,0,3 => 0x1a6724eb6c1bdbc93dcf5
  | 3,0,4 => 0x4b6c64021d395c0c52b95
  | 3,1,0 => 0x1273326a1a42e3fd8fa
  | 3,1,1 => 0xda5ac8da660245c71ce
  | 3,1,2 => 0x8758ae9d278312653877
  | 3,1,3 => 0x1a6ee8119d607ecac59f4
  | 3,2,0 => 0x4520483ec00853dee5b
  | 3,2,1 => 0x23dcca250925a21eb3f3
  | 3,2,2 => 0x73db5b8b93b534586bbc
  | 3,3,0 => 0x83703faf983d2d42a2c
  | 3,3,1 => 0x1ad5cc02f175cb8bac82
  | 3,4,0 => 0x58f4d75ea81ebb030a8
  | 4,0,0 => 0x8227cd7318be6409b0
  | 4,0,1 => 0x1e5da38239ca33759085
  | 4,0,2 => 0x1f22b5b2375d3beb841de
  | 4,0,3 => 0x17d7d684a9ace95997de06
  | 4,0,4 => 0x324842ac137b92b2e1d0de
  | 4,1,0 => 0x1158748303f75d35803e
  | 4,1,1 => 0xc491b3730f981ba95020
  | 4,1,2 => 0x75960677f28cd5113f140
  | 4,1,3 => 0x119f45611395a9dc83bf7a
  | 4,2,0 => 0x3b9d7ac0137afc9e665b
  | 4,2,1 => 0x1e3e8fd2463875073995f
  | 4,2,2 => 0x4d3ce7b26278cd9047d27
  | 4,3,0 => 0x6ca116328613988d244c
  | 4,3,1 => 0x11e3dd574ba3dd07c8568
  | 4,4,0 => 0x3b4de4e9c569d20206f7
  | 5,0,0 => 0x22405e7c9ab8d6f5134
  | 5,0,1 => 0x7fdb1c3f442af39e2a99
  | 5,0,2 => 0x82a440f75b303a3cfc3bc
  | 5,0,3 => 0x6139cdcdb57b462e3c6aa4
  | 5,0,4 => 0x9d21d059bce22a6f01acb3
  | 5,1,0 => 0x4891aca98848eb6fd61f
  | 5,1,1 => 0x31fe6bff86a7064a1815f
  | 5,1,2 => 0x1d30556e2c8e7d2d1e1b3b
  | 5,1,3 => 0x3711b8cf5d33b2d11bb65c
  | 5,2,0 => 0xeb8be96c04a43bbc163c
  | 5,2,1 => 0x75933cc3a2f1a8a29c33f
  | 5,2,2 => 0xf15e540d73b98262e0718
  | 5,3,0 => 0x19fe9ce733b77a56fae67
  | 5,3,1 => 0x37e813b0cc6012b8520e5
  | 5,4,0 => 0xb9536b5a88eab04655c4
  | _,_,_ => 0

def chart43 (d a r : ℕ) := if 4 < a+r then 0 else data43 d a r

theorem values43d3 : Census.Moments.first 42 3=18 ∧
    Census.Moments.second 42 3=15 := by decide +kernel
theorem exact43d3 (a r : ℕ) (h : a+r≤4) :
    chart43 3 a r=Census.Packed.price (2^72) 42 3 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values43d3.1,values43d3.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart43 3 x y=
      ⌈((2^72:ℕ):ℚ)*(18*Census.Moments.due 42 x y+15*Census.Moments.due 42 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values43d4 : Census.Moments.first 42 4=192 ∧
    Census.Moments.second 42 4=228 := by decide +kernel
theorem exact43d4 (a r : ℕ) (h : a+r≤4) :
    chart43 4 a r=Census.Packed.price (2^72) 42 4 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values43d4.1,values43d4.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart43 4 x y=
      ⌈((2^72:ℕ):ℚ)*(192*Census.Moments.due 42 x y+228*Census.Moments.due 42 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values43d5 : Census.Moments.first 42 5=600 ∧
    Census.Moments.second 42 5=960 := by decide +kernel
theorem exact43d5 (a r : ℕ) (h : a+r≤4) :
    chart43 5 a r=Census.Packed.price (2^72) 42 5 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values43d5.1,values43d5.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart43 5 x y=
      ⌈((2^72:ℕ):ℚ)*(600*Census.Moments.due 42 x y+960*Census.Moments.due 42 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem audit43 : Audited 42 chart43 := by
  intro j hj a r _
  by_cases h : 4<a+r
  · rw [chart43,if_pos h]
    simp [Census.Packed.price,Census.cut4 42 j a r (by decide) h]
  have len : j ∈ Icc 3 5 := hj
  obtain ⟨l,u⟩ := mem_Icc.mp len
  interval_cases j
  · exact exact43d3 _ _ (by omega)
  · exact exact43d4 _ _ (by omega)
  · exact exact43d5 _ _ (by omega)
#print axioms audit43
def data42 (d a r : ℕ) : ℕ :=
  match d,a,r with
  | 3,0,0 => 0x4480bcf93571adea3
  | 3,0,1 => 0xffb6387e8855e73c56
  | 3,0,2 => 0x10cbb93210cde1c4efdb
  | 3,0,3 => 0xf63998ebfde519f6b77b
  | 3,0,4 => 0x4b6c64021d395c0c52b95
  | 3,1,0 => 0x98bcd4b04fb2d9c473
  | 3,1,1 => 0x805b0f104a07943b481
  | 3,1,2 => 0x57129dcda9f791eb0b93
  | 3,1,3 => 0x1a6ee8119d607ecac59f4
  | 3,2,0 => 0x2d3f6a44acc09e64303
  | 3,2,1 => 0x18ae5fce79df37f9d6bd
  | 3,2,2 => 0x73db5b8b93b534586bbc
  | 3,3,0 => 0x5e5f909d7cdb0a015e7
  | 3,3,1 => 0x1ad5cc02f175cb8bac82
  | 3,4,0 => 0x58f4d75ea81ebb030a8
  | 4,0,0 => 0x4113e6b98c5f3204d8
  | 4,0,1 => 0xf2ed1c11ce519bac843
  | 4,0,2 => 0xfc7133845c7ca59814dd
  | 4,0,3 => 0xd614553060c0c7ea9a456
  | 4,0,4 => 0x324842ac137b92b2e1d0de
  | 4,1,0 => 0x8e307a57c8cd659150b
  | 4,1,1 => 0x6f11f62641d05964791f
  | 4,1,2 => 0x47b9dce608151b03946f2
  | 4,1,3 => 0x119f45611395a9dc83bf7a
  | 4,2,0 => 0x24ee4178e790769d06b7
  | 4,2,1 => 0x139f4466714f29ca9aa29
  | 4,2,2 => 0x4d3ce7b26278cd9047d27
  | 4,3,0 => 0x496ad647b8dcc3dbf02a
  | 4,3,1 => 0x11e3dd574ba3dd07c8568
  | 4,4,0 => 0x3b4de4e9c569d20206f7
  | 5,0,0 => 0x5e3103d6a97c4f21f4d
  | 5,0,1 => 0x15f9a8dadfb761df2f525
  | 5,0,2 => 0x16abd705064058f5bc525e
  | 5,0,3 => 0x1238699aa2a1aa3830e306c
  | 5,0,4 => 0x350836517c8c54b8aa2a493
  | 5,1,0 => 0xcb1c449a1ccca9b3eb50
  | 5,1,1 => 0x96b7d76b3ed9c383a1a52
  | 5,1,2 => 0x5da82a4003dbcceb5a4c02
  | 5,1,3 => 0x1295fb2c62a7d92692f3f21
  | 5,2,0 => 0x2fdbabdc4e6b9d4ce3cb7
  | 5,2,1 => 0x18ddcacf55f442ac6f9d19
  | 5,2,2 => 0x51763c5e23db68ce2bbfe8
  | 5,3,0 => 0x5b42674ee62ff2b8d04b0
  | 5,3,1 => 0x12de537211c6d31e354b39
  | 5,4,0 => 0x3e8c276e8e359b7e23588
  | 6,0,0 => 0x288a2fd57b20c66c11b8
  | 6,0,1 => 0x9754566ee1aed658346b0
  | 6,0,2 => 0x9b6f5e7164dd90317612bd
  | 6,0,3 => 0x78b1c4d14881a034fde605b
  | 6,0,4 => 0x11ad67707ed97192e3636db8
  | 6,1,0 => 0x56b78c231460060661163
  | 6,1,1 => 0x3e403e6f8e59e1335f7482
  | 6,1,2 => 0x25a967fe5d35629ec1c1b2d
  | 6,1,3 => 0x631fe6420e29db7865150ae
  | 6,2,0 => 0x1323bc3efa61467cd72843
  | 6,2,1 => 0x9c7f57654c5fc0ebb65148
  | 6,2,2 => 0x1b276974b69e7844b93ff7c
  | 6,3,0 => 0x235ddc77e20ce9f2260db9
  | 6,3,1 => 0x64a1bd0b0979bb4bc6e683
  | 6,4,0 => 0x14d9627a2f6733d4b672d1
  | 7,0,0 => 0x1895b3d1f00e2c4a6886b
  | 7,0,1 => 0x5bc58586692dd45cc71342
  | 7,0,2 => 0x5e1ee8a79d496fd43a661b2
  | 7,0,3 => 0x4837575ad74a186850d9fca3
  | 7,0,4 => 0x9aad491855eea1c545a60004
  | 7,1,0 => 0x3471e04a96c4d4c69a4fe8
  | 7,1,1 => 0x25373bab77919f462bf64ad
  | 7,1,2 => 0x164c3d1acb400ab82066fa96
  | 7,1,3 => 0x363571ec1fbee405d74781ef
  | 7,2,0 => 0xb4f02056f772b9bd6ebe9e
  | 7,2,1 => 0x5be3f103f6d1b39d71f5cf9
  | 7,2,2 => 0xed98dabd3dea9c5954efb77
  | 7,3,0 => 0x14a5c91d4d02277a8bbe484
  | 7,3,1 => 0x37087362092e926d70c60f7
  | 7,4,0 => 0xb66e1dad1ec705853c6ca3
  | 8,0,0 => 0xb3d1f00e2c4a6886a4c2f
  | 8,0,1 => 0x29f3e544c25e17efe5fa2c8
  | 8,0,2 => 0x2afef23fb6524feb60eccb39
  | 8,0,3 => 0x20ccaa70c492ebeec9ba0c1b6
  | 8,0,4 => 0x4306d2dfe0f8794cf383aaac7
  | 8,1,0 => 0x17f18404a3603b344b80d45
  | 8,1,1 => 0x10e5571fa675e8581f991f0c
  | 8,1,2 => 0xa132b36c8a083ac083b9e3ce
  | 8,1,3 => 0x177d8f3ba75b40ad329efc91f
  | 8,2,0 => 0x51abcc5cbdff2f5d98f0734
  | 8,2,1 => 0x29590dc74913a18b886d2cd9
  | 8,2,2 => 0x66f56fda89c3880493bd35e0
  | 8,3,0 => 0x943964fee5008d9b0a90b4e
  | 8,3,1 => 0x17d8fecc9d942e629fcd4af2
  | 8,4,0 => 0x4f0d95649e674f3133c8acf
  | 9,0,0 => 0x4260ff1d3b597795b3d1f1
  | 9,0,1 => 0xf7c8821e1bfbbd60e64d96d
  | 9,0,2 => 0xfd285ffaa5459f768eab9103
  | 9,0,3 => 0xbc41146c8c6450b6ed3ad7eda
  | 9,0,4 => 0x12d9eb4ef745e21da47d08007c
  | 9,1,0 => 0x8c9cfe5c9cbec2a87019a52
  | 9,1,1 => 0x60cb97db9e271c22e0fc19e0
  | 9,1,2 => 0x38796cb765b94fda550784aab
  | 9,1,3 => 0x69b5048c711aa30b63cb70908
  | 9,2,0 => 0x1c7aa2b0978280a0f28465a6
  | 9,2,1 => 0xe357148a4fbb44c5fa7fd55d
  | 9,2,2 => 0x1cf5077576befe41498d37270
  | 9,3,0 => 0x323d4dcbcdd97c15d9cdca7c
  | 9,3,1 => 0x6b507a98c51ad0bbcf1bd13d
  | 9,4,0 => 0x163bd2044c8d0e45d69070a2
  | _,_,_ => 0

def chart42 (d a r : ℕ) := if 4 < a+r then 0 else data42 d a r

theorem values42d3 : Census.Moments.first 41 3=18 ∧
    Census.Moments.second 41 3=15/2 := by decide +kernel
theorem exact42d3 (a r : ℕ) (h : a+r≤4) :
    chart42 3 a r=Census.Packed.price (2^72) 41 3 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d3.1,values42d3.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 3 x y=
      ⌈((2^72:ℕ):ℚ)*(18*Census.Moments.due 41 x y+15/2*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d4 : Census.Moments.first 41 4=192 ∧
    Census.Moments.second 41 4=114 := by decide +kernel
theorem exact42d4 (a r : ℕ) (h : a+r≤4) :
    chart42 4 a r=Census.Packed.price (2^72) 41 4 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d4.1,values42d4.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 4 x y=
      ⌈((2^72:ℕ):ℚ)*(192*Census.Moments.due 41 x y+114*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d5 : Census.Moments.first 41 5=3240 ∧
    Census.Moments.second 41 5=2640 := by decide +kernel
theorem exact42d5 (a r : ℕ) (h : a+r≤4) :
    chart42 5 a r=Census.Packed.price (2^72) 41 5 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d5.1,values42d5.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 5 x y=
      ⌈((2^72:ℕ):ℚ)*(3240*Census.Moments.due 41 x y+2640*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d6 : Census.Moments.first 41 6=17280 ∧
    Census.Moments.second 41 6=18180 := by decide +kernel
theorem exact42d6 (a r : ℕ) (h : a+r≤4) :
    chart42 6 a r=Census.Packed.price (2^72) 41 6 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d6.1,values42d6.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 6 x y=
      ⌈((2^72:ℕ):ℚ)*(17280*Census.Moments.due 41 x y+18180*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d7 : Census.Moments.first 41 7=151200 ∧
    Census.Moments.second 41 7=176400 := by decide +kernel
theorem exact42d7 (a r : ℕ) (h : a+r≤4) :
    chart42 7 a r=Census.Packed.price (2^72) 41 7 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d7.1,values42d7.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 7 x y=
      ⌈((2^72:ℕ):ℚ)*(151200*Census.Moments.due 41 x y+176400*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d8 : Census.Moments.first 41 8=1048320 ∧
    Census.Moments.second 41 8=1290240 := by decide +kernel
theorem exact42d8 (a r : ℕ) (h : a+r≤4) :
    chart42 8 a r=Census.Packed.price (2^72) 41 8 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d8.1,values42d8.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 8 x y=
      ⌈((2^72:ℕ):ℚ)*(1048320*Census.Moments.due 41 x y+1290240*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem values42d9 : Census.Moments.first 41 9=4717440 ∧
    Census.Moments.second 41 9=7620480 := by decide +kernel
theorem exact42d9 (a r : ℕ) (h : a+r≤4) :
    chart42 9 a r=Census.Packed.price (2^72) 41 9 a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values42d9.1,values42d9.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart42 9 x y=
      ⌈((2^72:ℕ):ℚ)*(4717440*Census.Moments.due 41 x y+7620480*Census.Moments.due 41 (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))

theorem audit42 : Audited 41 chart42 := by
  intro j hj a r _
  by_cases h : 4<a+r
  · rw [chart42,if_pos h]
    simp [Census.Packed.price,Census.cut4 41 j a r (by decide) h]
  have len : j ∈ Icc 3 9 := hj
  obtain ⟨l,u⟩ := mem_Icc.mp len
  interval_cases j
  · exact exact42d3 _ _ (by omega)
  · exact exact42d4 _ _ (by omega)
  · exact exact42d5 _ _ (by omega)
  · exact exact42d6 _ _ (by omega)
  · exact exact42d7 _ _ (by omega)
  · exact exact42d8 _ _ (by omega)
  · exact exact42d9 _ _ (by omega)
#print axioms audit42
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
