import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,29⟩
def factors := Factors.ofNum 4263 5128 4421

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d3421b108878dfe000000000000000000000000000000000000d5421b108878dfe000000000000000000000000000000000000d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨46,65538,0xd5745ec4095ce6300d546730018b8ec300d5f0fe4e026a70e00d5b3d180ac601c600d74b38beb0a816700d72103310a8042400d7b8017bfd25c8500d77a2274bd8434500d91d8a926e8485f00d7c5b96ffff351600d91ede8ee5c04cb00d31f5c66b073449⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨39,65538,0xd77b1a8317b54e400d77da90a7498b3d00d77f56eaa70201700d74181bfba2049200d74edfddbbdd21e00d7567dbde9d45a600d3213418205368000d511fdfe726904c00d558380db04bf9a00db7d7181144d3d700d75e9c4aa81b8c800db9e676dc47247d00d77a6cb694af3e600dbb080a4fa2ac0f00d7807bc9c07c00a00dba1e264a53010a00d75b53102409a4400db4561aec8cc93e00d58332c689518f800d733940ea94927300cdf23c0bbca7efd00d7765f10f4804d500d778ed985163b2e00d77a9b7883cd00800d73cf05bfa07f4800d74a4e79fbc4cd300d751ec5a29bc05c00d312d646110957600d50acf156ac3fc700d5510924a8a6f1500d907a3f06b34a2c00d75a7df4e872d7300d91ecf62b6f3fef00d775ea785c9f32800d92bcee46babf3b00d77bc0579d46ffb00d92265839721aa400d756c1ac63f14fa00d7c3bf638939e6b00d57c03dd81ac87400d3944efb6acad3600cdd2568a9188969⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69044,0xd70885d140e768000d70af5500eaad9f0000000000000000000d553d1cdfbb2ae000d5652a74797713c0000000000000000000d11ff1c356f791d00d1c614c4173d12700db9a6c69b0ad58f00d76785856a3491b00db7bee8977857a100d747ce0802281d300db47ad328ae250b00d70ca0d6193921700d9f7565022e7d9200d5706b0a52f2ac800d9255eb730b3b9b00d3247bb15eaa88d00d365aeb18ac7a2700cb689eef2859ed10000000000000000000d700415739f719000d702a9d51897ae80000000000000000000d54495001f4489500d555bec68bb46c40000000000000000000cfdd2ed4eb0b11500d1928400cfd26be00d91e71b390299c000d75e8315f76001200d909f32d0fd759400d73f086ece517ec00d7cc0b57c7310e100d70450959f8fb0300d762c11b114260d00d560e19d9525c1c00d59e277c99c756c00d30a05fc649cd7e00cfec1a9bf7edce300c9c8a7224493d87⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,76452,0xd5111160bae0786000000000000000000000000000000000000d3340b5581b49f1000000000000000000000000000000000000cf23618864c7cad00db16b1c25be8a3000d5d787b526f9ee100d9d0f5e6fee8ab200d581530aefba6e300d963884ca26e15e00d513a2a8efa905800d7dcb44d08cdd9f00d342ea3e98d861a00d5d83207265ec8500cf9c3ec1220459000d10675c23ab212e00c7cc77eb5303889000000000000000000000000000000000000d3fc96c00de767d000000000000000000000000000000000000d31483cf7ae6e35000000000000000000000000000000000000cdaabe8f8f1023800d787a1dc113ecaa00d5c11d43b8865b200d747f34d6147acd00d56c5babf3c931c00d5f715e908184d400d500ca97fc11f6b00d552d21d4355f7600d322eeaba971db000d3507a8b1aa177400cf48561f14831f100cd6c6d06ea6c67c00c70dcf76a7e81c5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,81912,0xd58fe41ddec3b1e00d3adc1fbbf94dec00d539988f8b648d200d34283705df6c1300d3bd3f796b4dafb00d199b337f77304700d31246c60dd233800cf947c55fde32aa00cfe554dde6c14ab00cb647761ac7a1ac00c9cc43edcb0367400c321cd4ff4cfe0d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,86104,0xcf11e72a3282b3200cf1926dddd3369100cf1de9a3772173300cb9cd126efffced00cbd60387c15774000cbf69a8ec09a93d00c519a0a1b1554d200c7581fa676faee700c7c678665947f4c00d5b0009331b786300d15c7691f335b3c00d53b0dd888a16c200cfecf7fe16bd3f400d396bfe41c9da4100cf2127facab7ccf00d1b6bba9d5aee9700cd05a45f2e6ad2000cf3a007f71218dc00c905006f4fe392900c789ae3b5e5d18d00bf3e6926e30b44c00cf129268087d79e00cf19d21bb32e2fb00cf1e94e14d1c39f00cb9e33aa4b84a6100cbd7660b1cdc4b400cbf7fd121c1f6b000c51d370f6fd283a00c759eadd563989a00c7c8439d388690100d513553d493b77700d15d323cb983ef900d393bf1486dc8f600cfee04fb49c87ef00d305be6dfa6c41700cf21d338a0b293b00d11c8c04f897bbb00cd0655a0dc2d3db00cd9ce1a8433370300c905e60abf82e0300c5e8a6b4ed4cb2a00bf424c78584dfc3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,88972,0xcb74d3bcf2d9a7800cb7ded2b0509e680000000000000000000c91f3689cdc73d900c942d69370f3cf00000000000000000000c1ea22b43f78edb00c3df813fec23d8d00d33a9434524bf1200cdf4ecdada837a400d1bc40ee0e727ea00cd56c1aea9efdc700d115b104e6693af00cb843f456d07a3000cf264bcd5f6720e00c95a7e22cffeb9200cbb2bf5c7cf6b8600c54e703cbab128500c3dfef33414cae500bb994e99e81987b0000000000000000000cb7668f934f83f700cb7f865d06511940000000000000000000c9206b03f3b66e000c94419438a274830000000000000000000c1eb5a27fe4349500c3e0aa6becfaa4500d191e9f47735c0000cdf70a6f3b5f90f00d11d5647b1ce65b00cd5830f9540c3b900cf6605742f5299100cb85db2a16f8fbf00cd7dc767a10497e00c95bc9d76c7808a00cb1c4035036917d00c54f301b2e7ad0500c33287de887f81c00bb71d59d1f929de⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,90340,0xc7f819f57580bdb000000000000000000000000000000000000c5958470d0b356b000000000000000000000000000000000000bfaf6f6509635e000cfaf7521725b58c00cb556a32460378400cf2c497b55cfabf00c9cc8b4423c68c300cd72152bb0c65da00c900cb819bfa2f600cb82d5149d88d5c00c5bdb4b2391c1e200c916bafaca0358900c173123e0c138d500c12ebb35bc9f16600b7c479913c32938000000000000000000000000000000000000c7fa9f933b340fe000000000000000000000000000000000000c596cc91676fa95000000000000000000000000000000000000bfa91f53ee2f25900cf13eaac3b3f4f500cb576edca4fb69900cd8222ce8634b0c00c9cf1f8214d041000cbdd8673c5f265900c902124b0ddb3a800c9f612e4686bd5900c5bf16b82548bf700c76c7c5f23a6c0e00c17048ae8dce5fc00bf7eabf5639899d00b793c7c8c4059df⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨511,91294,0xcf42d13c36a49b700c7cf5637af99b4e00cdbc1a1c564921100c7342abeaf42b2d00cd0cc3a2124e52b00c54f6d7ddb3af0500cb0fdadde979fda00c311c7ed32931ea00c76b7a7a92d2e0700bd6fd290293e6ec00bf7c265654be4e700b3b719ad020738e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92582,0xc17f007c7a3f3ad00c18adf11acc7c4e00c192aab92b459ca00bdf92e993e09f6000bf234e2aecbd60900bf395d3ec982e4d00b76bfd938b632a500b9784071922d4e900b9ea1d21bfb211a00c97a4adcc858a5800c52861fbe7043b900c7ff853324a928500c382945f6c52ad500c72d5e661ab28b000c197fa5965a989500c5247e26bd2870900bf475cad9eca25700c16bf3fc571949900bb17e62f909045100b98d5a62ec0ec2b00b16a273a4c5ecf600c17f007c7a3f3ad00c18adf11acc7c4e00c192aab92b459ca00bdf92e993e09f6000bf234e2aecbd60900bf395d3ec982e4d00b76bfd938b632a500b9784071922d4e900b9ea1d21bfb211a00c97a4adcc858a5800c52861fbe7043b900c7ff853324a928500c382945f6c52ad500c72d5e661ab28b000c197fa5965a989500c5247e26bd2870900bf475cad9eca25700c16bf3fc571949900bb17e62f909045100b98d5a62ec0ec2b00b16a273a4c5ecf6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨412,93451,0xbdda5e65331489a00bde7c0f1d23827a0000000000000000000bb4c24cfbaa377400bb7a383173fe3bb0000000000000000000b525477d57bfd2100b709f248b76ac7f00c5d34db295f0b6900c16caef329df5d500c5394e7ca15715600bfd80c2145340b100c36fd0dcbd83a5400bdf1125165ce9a500c16af3c2086def100bb98e056b5e5d1b00bdec7977d19c1cf00b76da4cf59470e800b70f97ac21653b400adb9f81e173c5950000000000000000000bdda5e65331489a00bde7c0f1d23827a0000000000000000000bb4c24cfbaa377400bb7a383173fe3bb0000000000000000000b525477d57bfd2100b709f248b76ac7f00c5d34db295f0b6900c16caef329df5d500c5394e7ca15715600bfd80c2145340b100c36fd0dcbd83a5400bdf1125165ce9a500c16af3c2086def100bb98e056b5e5d1b00bdec7977d19c1cf00b76da4cf59470e800b70f97ac21653b400adb9f81e173c595⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨482,93434,0xbb2e45323ac1f59000000000000000000000000000000000000b7cb491fdf616bd000000000000000000000000000000000000b1f440489ba8b3100c31e98917db2a8900bdbf58514098bac00c181117497c9c0e00bd2284d2d507b7b00bfc7085419a0e2e00bb34aa67eeee63800bdc6b76e9f3186900b7fd434c436c9a800bb39273228f0f4800b39c61278f052dd00b34d6c18173b51900a9f4f77d0918f21000000000000000000000000000000000000bb2e45323ac1f59000000000000000000000000000000000000b7cb491fdf616bd000000000000000000000000000000000000b1f440489ba8b3100c31e98917db2a8900bdbf58514098bac00c181117497c9c0e00bd2284d2d507b7b00bfc7085419a0e2e00bb34aa67eeee63800bdc6b76e9f3186900b7fd434c436c9a800bb39273228f0f4800b39c61278f052dd00b34d6c18173b51900a9f4f77d0918f21⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨575,93283,0xbf61b2f659f09ff00bb143a7bb3250dd00bddbb4ea415a53000b966fef319b903800bd188eafa34f6c600b77b7cd3ad44b0f00bb14aea967c222000b52d501c46bca4600b76b4d23751201500af9d154e4fefa0b00af79dd63927b8ac00a5f63fa3ebc0756⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨341,98886,0xb3e9f9dd81ca0a400b3f91d70244da1c00b5018766d63f1cf00b130ee9f5cce89500b15f15b62cbc40200b17961c9c7c612184a9981ca46f866ce00aba910189bb6d9500ad17131b903a3b300bd3b60452f13a2e00b7b0d16d0835a0b00bb8f07c157378a500b70815a661d2ffa00b9b7f349c6db88500b504ea78cdf36f900b7906eddeefad1200b18a11b8fc8c91f00b3d826bdf34102800ad3fccb4b77a1cd00abebc3d9272c88400a373aa00cf19dae⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100054,0xb1333498640b9d400b13bc229dc140710000000000000000000ad9583de6ee056500adccbfbd36c9c3f0000000000000000000a752849809d143400a92eef4e892094400b98dd5be752646000b50d7236bd20bb400b7f278fbd56e0f700b346065269887a100b711cddd7f1931b00b141b65ac0e60b700b3fabce149ecbdc00adf17d6664bc97a00b14376cda236a5a00a9a213f8c9f43eb00a9521b624c24288009fe62f03c1cc9f6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,100296,0xad8d351b935678a000000000000000000000000000000000000ab1b0cb58ff6186000000000000000000000000000000000000a524d358b4a1f6d00b5f6054f67491c800b151125410b46fb00b53a53f02b151cd00af983dbada1ffb500b35ab40e794626300ad9571ef26b4da700b143c862c48a4de00ab39312f5faf27f00ada18935c9f60c900a5db8e4342b9a7200a5acdd55bd8d67b009d186f2cecf1ec5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100559,0xb34147d894a2a0f00adab0e8a0096fe300b1910327a17e81c00ad01aa55f3a2d6b00afb7a4bdfa98ab400a9fb24d5670140d00ad937b3dee70b3100a777d776ccbc4fa00a9eed2ca749fc9b00a1e9b631a0b9a4000a1f511dae363ae8009923f2105a15300⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨317,101633,0xa722ee93713159900a72be7a4296f8bc00a731cc49bdc9e0100a363bcce2cf573d00a398e245196dbe500a3b72a7a5e48fab849be310a340f7684009ded27d8f27b86d009f425feb954e71200af9d5f741e2e05f00ab0e94c5c9ac53300adfd39ea13e391b00a9418dd0c47d95800ad1192ac514d76b00a735d01e7767c9000a9e6849d6af268e00a3ca61c0531d61900a71a584b7c2070f009f70c353de4219b009f2d3ce5ef8a89c0095b921273999726⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102441,0xa36f7a3d03c856200a379a0dac67d39f00000000000000000009fdec08d3f8847b00a10f5cb9749562900000000000000000009995ff0f7548472009b64f338f63e10c00ad03cfb0f59bb2400a7506f02d70944400ab3e256977ca85000a58df7e38cce75f00a956006243d2c0400a380b1be85e2a1b00a736777fd67bc4000a124a221786f92800a3872922f557d2e009be8f3b978cd7c1009ba315789c91a48009323c1f5931eec0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102450,0x9fdfab985ed10a70000000000000000000000000000000000009d51e81d5f03c760000000000000000000000000000000000009762a45e3c2142800a948ca48a55a64a00a3a6bb7448d33b400a79353381b7374500a1f5befedad160800a5b46c9b8893b9d009fe97e0155ee72700a390cffd7a4f049009d750c8783cda39009fff274cccda22200991b4e00c997ef800990d85049176f43008f5648c5a850df7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102559,0xa5a76a4810e778e00a10dc899290141c00a5034248722c082009f3f8e1c4a6966a00a31753a2782a63a009d3583e0340323b009ff9395db5174f30099c5fd762d7d708009d335c4aac95d4000952a9e209ed5ab000953ed799711001a008b4fc49e0a5d2a8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103199,0x996abe99bdf6e190099753ae4822ed5600997c3a411211b9b0095c19df48a310b70095ff89327202024009711451da5b3dc7008f2e177a8cc4c6800914318ebd83367f0091994c5389cd2db00a30e3f831e03b75009d5786b886f768a00a1481a38137e65b009b9287265089c22009f5c7fe962b4c10009980dc8cc78fdfa009d336fc7260c64d00971c44e730642ff009966790eb67802a0091cff879ff8882a009168f8247e46a460087faa3e782a4217⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103422,0x95bb3429a72fc690095c7603e686440e0000000000000000000931e1caaf00826f0093445a88548c1ca00000000000000000008b7e9b0ceeea5f4008d933a622550bbc009f45e09d00892f500999d3172a680f2c009d8abbb0df1fd8a0097e3a02db396859009ba45dcfbd578b40095cfb768ecfb3b800997a25b86ce9a7500935d60a2fc6b5ad0095d626ee9497b15008f18f5bba49c2b9008d4d91efff738f700810d87e2dff5400⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103250,0x930886f29128d1f0000000000000000000000000000000000008f62b1cb6a570d300000000000000000000000000000000000087ab5b0b1d16fe0009b7b5aa178b01bb0095e0c59cbf993420099cc5db72b9423900951a11c970a77bb0097eb3d646a103f600930e41797c4dceb0095b92cb6fd9e33f008f8c4ca580076b2009308f0ccbf820100089ee9dfcafa1ff000857ea938701ebd30079858b85a4b2d52⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103671,0x97b6f928ed012e2009315ac31d439cce009708470d324ed9100914268460defca3009514a7325008d32008f2bc590ff0175d0091d94f35d68427c008b8c1a7cca70115008dec2ef8d5c0f0d0083f76aba3376e87007d67818347bed1300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105678,0x8b103e6f565262b008b1e1a9fb085f58008b25f39eadc91fa0085d83a26be60d6800872f97ae5d62f2c008750d04b131c1a9007b37057f32c74d7007f7c55214d7df7100810455223af59f50093e8dfc649e2a92008f32c3d613bdfc000931ea5a53cd3b1d008d58a8a2eea9e1d00911d41c9cd5943b008b2b4c824d68555008dbb3661989e348008765cd18f607d390089689a0e824497600812dd07d3706f880000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108403,0x870679ac1f91275008712d778c567a27000000000000000000081bd090316bb63f00831f938e2e751b3000000000000000000075d48c92f78d2e7007b882fe15e8a6f1008ff8b5cde7389da008b394d374c7453a008f1fc06f35b907c00895528f37e600d7008d1488ee8d9697000871b0c4ced686100089a3183f2ed2ad9008347adb7ba5151c008571f8bffcea971007d3738ba339bcab0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110304,0x81fbc5454d4cdab0000000000000000000000000000000000007dd77ab8329370200000000000000000000000000000000000071e32738e6b0b9b008bec9b1a57dc78300872f839d286b4ef008b1400cce2b071100854485c3fdda8540089047813e836d30008307778907d1295008586e392f6dc190007f269f0d5728552008163fd069b27f0e0077d4d9c085197890000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111578,0x87d0b2d53fdb3ec00831ce68d4c26ea20087010de44993f0b00812c3cd33ca3d090083dbf7c69942436007dd9eb0fd87e21d008158436283abb180079d78cb892fbb59007d1bd038a228ed1006f20cc9e09fafec0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2742018180938393860219826540770058551723410086959029160838227735

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
