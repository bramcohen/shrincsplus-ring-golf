import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,26⟩
def factors := Factors.ofNum 4263 5128 4421

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨46,65538,0xd5d4d88c5fc1916000000000000000000000000000000000000d7319501c47fd64000000000000000000000000000000000000d7654ded022939900d9109f04f44395d00d508ec3c97e64e600d96be492def634800d561c2f82d98d2e00d9e53d8ed9e9ead00d5d55a423cf7b4800db42bc0740cdf4600d73337d95a1daa500dba5a51f28e212800d7716dee2e42c9c00dbc43efa5ab293d00d30b844bab72b7d000000000000000000000000000000000000d720b1ff377b41b000000000000000000000000000000000000d778161633bd60b000000000000000000000000000000000000d7b68b5f06323b000d5745ec45b152a900d546730063aa99300d5f0fe4e70f3b5800d5b3d18111d217d00d74b38befb8868600d72103314f3465300d7b8017c6297c3d00d77a22751a8d78d00d91d8a92b338a8b00d7c5b9707de83be00d91ede8f42c991400d31f5c695a65cde⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨137,65538,0xd79f058263470f600d75664aea1685f800d7c3f7001f9199100d771fc295460e5700d7d9983b1c63dc900d778c86cad070a800d7cd90d24770bc600d7565fbafd1aff600d76d7a9bd5dfe0d00d580f94931e781000d392a32a18e337200cfb56b2b20bc26b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68863,0xd5f74333727303500d5fdedcea9a9b5100d70127542895dab00d535a91ba4c253c00d54dde132a640e800d55ba905a52c7b900cf962845be4a70800d1a6a5d10f412f700d30ee8d792afd6000db89f9e5db67ea700d7590cd7211816000db6d30600c1af8b00d73b1e11061b9d500db3b5c22fe3e04800d702a524827593500d9e5212a43b9beb00d56469a270048a300d91df3f2b7fe38d00d3336060621c63a00d3a4742556bd2a800c9bae30ae4bcc8000d5f3ccfb33abfd200d5fa77966ae2aef00d5fed8701264af300d53304c87c3ccae00d54b39c001de85a00d55904b27ca6f2a00cf89a7c644ab43f00d1a06591527199400d30bc8b7b4480ae00d912ece4ee267b400d756e29fcb3519700d7ff26bc2430a0200d7391ca8803e7b200d7ba94af2baa2f100d700ea08631210300d755a91f2833e7400d561c54f477f01400d5930152bdde58000d330404083b498800d111ca0e3a82c5700c99ea579c3de8b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨633,75944,0xd3fd0855ec4fa3800d5020fc1b9cf4080000000000000000000d310c164f11edb400d3253dff4577bbc0000000000000000000cd2a865a5e653ce00cf1bb5cff15070900db05b35f82632b200d5bad77e0b4e38a00d9b59f0b49966da00d56aef380045d8c00d94f99ddc2df51100d504813c7d390fa00d7c35495e8ffad100d332af96cdc0a0300d5bcbc16102bdb700cf86c699576746f00cf288ade6667b7700c70b4460c18c1b90000000000000000000d3f500edb9d4e7d00d3fc0ddc0d70d3c0000000000000000000d30b065a79bf37e00d31f67d87afae880000000000000000000cd1270d3bd7a45300cf0eb498ee7094100d76fad325f14c2100d5b4f416b8b73d500d73490db56ed7f400d565df77bb71b0c00d5da98137d4cb9700d50074eb34624f700d54077cbd49e4e000d32cc83bee7cb4800d33c9385db95a8500cf792e8dafc3afc00cb9730d41591d3100c5ab10e7a83e586⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨494,81095,0xd1afc0d87267490000000000000000000000000000000000000cfa4da134f9c02e000000000000000000000000000000000000c9f9f58bb88712d00d90b11c5e14c4eb00d3b9282dc9c421100d7a0c80e204de4500d34ff445868328300d725cd6dd740d4d00d1b52be7d2ea88600d563a9b5169351900cfc16fadd48287d00d32c22022cd92d000cbb0cfaa6fa2bc000cb6c53a4bac49bb00c3118e26c33ca70000000000000000000000000000000000000d1a32b56a9f3d3a000000000000000000000000000000000000cf93ef01d558870000000000000000000000000000000000000c9bc66e5dd392ac00d578e7975cf387300d3af22ace54a9c000d52763ab1fbd66800d347a685022813800d3a1d4e09d4702500d1a8842c09896c600d1fc83aa8cd8c2800cfb026837365e0700cfaf3c53a135c4000cb8ead25bc08ba300c7f9564d7900f5200c1af8e36255933b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨415,85301,0xd3435c85238a04400d164b5bf4f346f500d1e0b6cf1acbeba00cffe5c15f0ed39600d13d7e11370541800cf2ee9e19ba084300cf60fb5ba35e46800cd0d896d4e3270b00cd03976b012384100c764bd65acb963500c526244c40808df00bd78d2129921fbe⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨284,89077,0xcb6c2ad3683b24500cb76e2de6d35c9f00cb7ded13ed4a67400c7e52b38e303c1900c918b2d778dd2ff00c92e6a60e922d0c84c1299a0d7c2abf600c355795f201566800c3c3e7cb82bf90900d345d21dd21764800cf034a3ff881fe900d1c97cc7f32b21000cd5fa27a9d51a8c00d1184c0777de37600cb82b8e926fd66400cf18405cecbb2ec00c93c3242e47770c00cb5a8dea8f91ca200c503bec3c1f0d0100c349bd23fb6968500bb1a3976c8f432e00cb6d112247f6cda00cb77c92d4cf173500cb7ed362cd0610a00c7e6de2857f964b00c9198c4f335801700c92f43d8a39da2484c12eed3ed9977bf00c3573d338efe03c00c3c5ab9ff1a82db00d1a04f68ba5e40a00cf03d5cc8aaa75400d12605c8e46bd6000cd606229e71dd5500cf6a1ad34f26ecf00cb839f3806b90fa00cd6d9ec403d946700c93d0bba9ef242500c9cdef2af201df400c504a0adf9651ea00c1b36271ff8691100bb1cfa05560513c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨393,91820,0xc7c5580583180a500c7d1dab4e8a8de90000000000000000000c539aca158fbdd900c5668c26fb6fd4a0000000000000000000bf02211d862b00a00bfe1652b2b1506400cfaeb13688a03ce00cb5290427c7a62300cf257cb5f58a8b800c9bd3c43c395f2e00cd5d591f6b901fa00c7da8ea14e7490200cb5a29897b5f45200c5846b4f7a751d400c7cda5fa2f169ec00c14f2e7e303db4400bfd89ede669627200b783d9b28e425700000000000000000000c7c73acf344863d00c7d3c2d205443920000000000000000000c53aea6f50c244300c567db642de06e00000000000000000000bdfe6d83cc0af2400bfe2177fda0b32200cf13be4c513031e00cb53fbed8f7a6eb00cd7a14373845d4700c9bf139b685307f00cbc3fd07b2fb56700c7dc7a5f4e8e07200c9c34292710760800c585c59ce16c6a800c7307a362e99daf00c14fb23ecc69bba00bf3a657571a497d00b7662322ae94511⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨469,92954,0xc51e72d788edafb000000000000000000000000000000000000c1ac69d1a3ac105000000000000000000000000000000000000bbc075a81dd2d2300cd0e9a378a041ff00c7a74e08330964300cb6cff2b071914a00c713bc8f9745b6200c9afa8400e4e1aa00c524813029e929700c7acd45ee59315c00c1dc966d394935000c5223ca91b1122200bd768330b3c203500bd2bcf83770229e00b3c1162bf9a6280000000000000000000000000000000000000c525ef506d9094f000000000000000000000000000000000000c1b95d5e40f2ca9000000000000000000000000000000000000bbd56be23f3114900cf30b125092724f00c7b1b5e049abe4700cd9afa5032bdfd700c71a7ae4a6022c900cbe60932201b71a00c52c028576533ff00c9e2da1fd9fedd500c1e9a6a927e878400c746cccd68ba0ab00bd82c19bc9923eb00bf519467c6c02fc00b3b385db46336bd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨954,93356,0xcb78b22502956bf00c5115a5a4ff47af00c9f9bbaa0db47cb00c362e1298205df500c928f7150adf8e100c1768e1f26b5c7900c7225ca8c46208900bf28d424cc78ccb00c37779b5909ca5600b9a116af6c15f5800bb813f6d47e6daa00b1110d6e2664f36⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨596,98838,0xbde4f39624be12f00bdf3e4c9377474f00bdfdb5115000fca00bb323d2711f3d7300bb5fb467c985cf600bb799c4af9bb7f500b3b99ecb0856d8b00b5bcf0e526d061700b721a8af4189e7800c735ae2badb05bc00c1aa68994eeaf3f00c5884a2394a507900c1048637e8b452b00c3b184a03f70eec00bf02325589ef54800c18cf4c027c464900bb8a0ca69da2b4a00bddd35079ab8d4800b74ac75f7059d3700b7056c20c7e783100ad9d073501a6c57⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99946,0xbb33eb67611cc9d00bb3c607db8150240000000000000000000b79d23ef7af969600b7d4055440d99a20000000000000000000b162afd8d4fb17e00b33caa62011edbf00c38c42f291c4e8100bf0bab801452a2f00c1f15f57e8f70e600bd44a6e0f48949600c1124a619fc1c2b00bb424394e05e9d700bdffb97e278a31f00b7f88321f3509b500bb4c4eff580c52800b3b2690e4b06ad400b36471ed532531800a9fe8bc671e41d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,100106,0xb79302d5204e03f000000000000000000000000000000000000b522d7e5d605d06000000000000000000000000000000000000af30cc3c8ae374700bff9877a886619000bb52952af80fd5f00bf3d568b0bd318d00b99b666527a161700bd5fa78db6849d600b79b38d06f98e6c00bb4ad92d8c9a9ea00b5410d8c84e80c900b7afcff7ed1d4e000afef6c29aec305000afbfa9b8ef5379d00a724dbd6f7de429⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,100367,0xbd474245f8b8f5300b7b1e8a94ed7c3e00bb99714824670a500b7068dc91a5d84b00b9c29ea3151287e00b503ba2129ef1ed00b79fd292e07277500b1840afaae2b9c900b500e24dba70fe500abfc4c5093e339800ad048dd3bd92d3800a32ddf74fb68501⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,101510,0xb12bdab346081bf00b1350b861bc28fe00b13b14ca84bd6f700ad6f93f6a3474df00ada6731cc826dc000adc5b6fc7d5324e84a5f0423948c6fc700a7fd4cd4f53e0db00a94d52de121e30c00b9a92055807ef2900b515782d56d3b9f00b90639e50d9dedb00b34a5184d14ad2e00b71a642d7f4c3d000b13f319240bbb7400b3f78e117ae740600add98df5275983c00b124e11c5f64dd000a97d78fdcdcc66300a9364f825b0b4ba009fc3758787c678b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨295,102431,0xad7b8f4d1e536cc00ad8600024458b1b0000000000000000000a9ee5e04c94e85900ab183847ed80bb80000000000000000000a3a05fea3d1611000a56ef0800d10e9000b70cffe28cd8c4000b15b21cc69b1fed00b5496f754009c1800af9ab9b3d80b2f100b362465c750379400ad8d444f6c3d15600b141ae01404083700ab2e305dc6233c200ad951119b83929100a5f7b57ac07277400a5ae32032517d78009d28f9b3533809a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,102546,0xa9ef760e46bc2f7000000000000000000000000000000000000a75c3ece81bf72a000000000000000000000000000000000000a16a1a5e69abbe400b355a61b481b42a00adb58b3e19e48a200b1a2ac856debb3100ad036796ba1e39d00afc48e212ed585100a9f996a0fdec2d700ad9f02a8ee2311d00a78089e792d541400ab07e7330fc722e00a3223b748bd744300a3129e43a3d4fef00995a34e68a44328⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102741,0xafb886d894c4aab00ab1776c072ab0ac00af0d38d0e9a5c3e00a94a5eece16d9c200ad216e291158dc500a73f3850b6bcfb500ab050026c3232b600a3d26f2b856b83f00a73c0d3adaa6145009f2fed432c93b6c009f43208ef68d37e0095501b579557bdd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103447,0xa374f89153bfc0900a37fc90692607a600a387008e2b8f3c7009fcba4b5079cdbe00a105a138989ce9b00a1179c8d66f5aba00993096dd589e33f009b4767b16f14a78009b9f236f30edb8500ad18eda393b694000a763745cd4ebc5100ab542fbda6ed35800a59f607f4e19ac600a9683c976a0166700a38bc80c2097aa700a73c8b2a0068ac100a122e985b1ef5f100a36ebdaecb3615f009bd6c86c07fa051009b6b16bce94a6f70091f95e97f0d834e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103718,0x9fdb97b58a1ca90009fe81eed22ef0f100000000000000000009d3920acbb405fa009d605474506ee2300000000000000000009706e345aa4b6410097de2bae414f97900a95d179f53bbff200a3b93824f46764900a7a68a9b47d804200a30218b375f654b00a5c266daf0eb869009ff0b4b0ca3a64400a3968ea8c995e6b009d79fc0e837d2dc00a100a398ab0c55900993fb6378420ecf009900028fa1d4875008f5543b7eeed312⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103169,0x9d2c46faad875e300000000000000000000000000000000000099a372004074c9f00000000000000000000000000000000000093772302148421d00a5a84cfaf4a8f7d00a10c4be34209d0500a50214776b95747009f3be1b4b3a1b8700a3154a344201e06009d3251389e67531009ff99c6b8632b2f0099cf0bafc0b3142009d3e50d394dd4e2009550788c0f168bd0093c4b37bd63082300876ae45d2dc8e9a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103094,0xa1f50c9c457af51009d3c8f2ba5dcd2e00a130404c93e99a9009b73900f0313051009f43ebcdcb4cf0b0099620467fcfbc35009d1ebcd484c780e0095f20de2453288000994645dbaafcab1008fd66b9a4e92c8e008d004dd493e0937008100022e14bd45e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104411,0x9558cba83209db300956929e960862010095726e7287da0bb0091544ec37d0ad210091a927944b99b9d0091d2ed24e23c0790087347a785c6481f008b67dd415d673e3008beaffabc7a863b009f2136684d5059000996b7df48788bdd009d589a9ccea5ed10097a07c0e64301dd009b60f999e7a7928009578bf0b8cf299a00992223b3fe4c0ba0091ed50d2ba1c3650095162d29c64cb86008d1c43248b0285a0083dc1ad5023bcc900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106403,0x91687d651b10efe009177b3aa2ef21bb00000000000000000008d661947371b057008dbb8896e60e68e000000000000000000081d0b7cfefe706c00877314af6931f8f009b3b15565912c72009588e0fa2393e8300996fcd987360f1b0093b819e1487421e00976fbac101f98a1009181ceac7d732e700952a59aeb01bc2f008df040529e1ba95009130a76ccde2fa40089257d24ff726e80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107710,0x8d79bd3a06580410000000000000000000000000000000000008993a1acf19bbad0000000000000000000000000000000000007ddf33e42c9812e0097497ab6b23895b009198b5e4400d7e500957bf974e6d075d008fc41e756e687e50093771d859999e6a008d8631d1564c53c00912d644fff9e3e10089e46f6d0773aee008d329413fb80fb50083bb9e5b34b234d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108776,0x934f537d69d6d89008d9e38b5991df7900917e1953d734e4f008bc3bed13a9ede9008f716cc1ccd64eb008979c567c997088008d1b92bffda79e100859faf31fa136160087f6a58eb17af4b007b1e701b19ef7210000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 28409685733449412704658712055377606860719295173820074924966065758

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
