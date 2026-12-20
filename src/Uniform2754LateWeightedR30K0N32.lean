import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,30⟩
def factors := Factors.ofNum 5351 10066 6042

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨580,65538,0xd5c0b41edcc4281000000000000000000000000000000000000d7238f415e717a5000000000000000000000000000000000000d7501d72702aa6700d9051396f19293d00d3fb8d4ce27266600d95c77fc4f85d1600d552dad7f84cf7000d9d06a0af93875c00d5c135d4b9fa4b400db34439969002f000d7253218f40f4e600db8fe300f8f968f00d75c3d739c4436900db9d13a5a56e5f100cfc5d3463651ce3000000000000000000000000000000000000d9118b2ccce4066000000000000000000000000000000000000d9635151433038f000000000000000000000000000000000000d998f48c552598300d75dfe71895cdfe00d735990e0489c4800d7d31c4470207b400d79d4903d3d893f00d937208ad52f50000d911daddd0b471300d99c750f854471900d96553f949f7f7f00db09ab17dc0f97800d9a7da9fc5e5c1600d9fe9ad2db0d92e00d1d47826c362585⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨847,65538,0xd97940d62addf2d00d938237b9c2e6c900d998bb0030e433700d94f3a99628530500d9a80c3f098455600d9511b4def5a79f00d994795d6f8996400d92930a2213f89000d92bc2fef0893a100d71f7c18047a76d00d32b683d8855dd700cdd0401fce93d07⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69766,0xd79430f98896e1e00d79a27deeed93d700d79e12b14879b3200d5c54305751a23100d5ef494bb103fee00d7039d9b57fd34000cf335c27a61b21100d1e19cdd124931e00d349cc9faf18d3c00dd50aceec20b40300d925ad9f0f1ac9e00dd32ce360ad6f9800d9070689765d43700dd01ad2316ad48200d7a0bde880376d300db792ac91581a2a00d70b3685166adc400d98d24a4ed3636c00d3804383ce5d96e00d1e321d08d61ccc00c91563c37e1482700d79530d83f4e53d00d79b27bda590af500d79f128fff3125100d5c6baf0f0a644200d5f0c1372c901ff00d704599115c344800cf398d9ae5560d500d1e4b596b1e6a8200d34b58fc7ee78ee00dbcd9606aed030000d9264f659fac36d00dba60bbb3336a6500d9079c89928105c00db63a45d4ce64e700d7a1bdc736eedf200db059344d14523d00d70bf27ad430ece00d9149f4f3944ad300d381cfe09e2c51e00d13a2a08b423df600c91d4ab60fb9d34⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨610,77608,0xd567fb1b42c3dc500d56dcac17ce76140000000000000000000d35b3f6cb3939cc00d37b6f0148555bd0000000000000000000cbb10397a699edd00cf1e0307e7a87c400db9578ca5234f9c00d75473104031c9400db4a182f691cd1c00d70ec4a2191e3ca00d9e6b7aa8fb3aa100d571cd112bec00c00d93431d42df22dc00d390a0af5cc125600d710e307ad8d29e00cfafd08d2f0fc9700cd7e68d23e4282a00c52e8ac63779c2a0000000000000000000d569e41d988067f00d56fb6b9320d9b20000000000000000000d35d87b0c53d7f600d37dc656f95428a0000000000000000000cbbc640c2f45c0600cf21553b282fe2800db17fc969f81ce100d75604fa456d34800d9c9d67fc62554f00d710124c8b35bbc00d952b12233d626e00d573bb0cdf445a800d7af30b6148d24c00d3930194f669b2800d57fb28da1e344400cfb36d783772fb200cd0d1d9de97912900c5236ceb0746df7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨639,83107,0xd30f06debf62d23000000000000000000000000000000000000cfde07e6fee6564000000000000000000000000000000000000c958ca36054ef9700d971df0880391a500d52e9dcce036bf000d91818446ccbefb00d3bdcb93a18c2f800d77a92c0154b43d00d313044b85d9d2100d5af37bd56ccc9d00d10366f35526c9e00d34616714a976b800cb895cbe2fb556c00c9a6c2ce2cf282d00c106e0b0a98419b000000000000000000000000000000000000d31148ce642a699000000000000000000000000000000000000cfe2a8b4fa2f944000000000000000000000000000000000000c95fc43cb285f4700d9009f924cab40400d530d80051707a700d7869857d18e3d300d3c137f24a68b9300d708f4fd081f1a000d3154aabbe62d7b00d52fb359cabf42f00d105cb9fb942d8200d1cec3d0608599b00cb8decc2591a7e400c92d92f569191fd00c10533376432348⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨713,87384,0xd58955ecd62ad7800d1c9d848d99025c00d51b7e1916437c100d13da2b5675567100d365edda9e4261f00cf66aa3e783379f00d17361523b201ce00cd23d4e3e160a9d00cdd9c9805c8735100c70e0885304c57700c518fabe3abf53800bb6b84b055a6a4c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,91342,0xcb7c4fe201fa12c00cb8900f7f258be500cb9156e0065e56e00c7b412bf54b310000c9034daccf39ec500c91ad111df7d96d3ebf4f2b811eccded00c1d0527b01f237500c33bc07694b66cf00d37cb1763d7867500cf2bfe1602e462300d30364deabdc47900cd892333db6d28600d12fabe0414430a00cb9704b0fbc4e2e00cf19b4711be74e500c929bcc30bb949f00cb228c2c80c375a00c36ee8f73ba429f00c145f8ba62873ac00b7cd8195a6d92b000cb7f8c88bd03a5700cb8c3d9ead6251000cb949386c167e9900c7b9c3a5f4dd09200c90626201f4ee8e00c91da9852f929353ebf6a7475d7ca60a00c1d954241c0e75c00c340414b21c48c300d376172c02aacb600cf2e0adf6fda80900d30096ca6f8b45000cd8bea74f6ac50700d12e242f2ea5b5900cb9a4157b6ce75900cf1bb23f898904800c92c95365bce46700cb2e6fd6285b2b200c37369cbc8b249400c14e19a561656a500b7d9c3947a53614⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,94551,0xc79e6e2dd144a4800c7ac111bdf11e410000000000000000000c3e1d62366afc0400c51ded285d9ec6c0000000000000000000bbf0d04a68221b300bf2171e7f11bcea00cfc268ee930f3be00cb5de8f64c3b6b500cf283b32a6f878700c9b9a9d3c18700d00cd4dcf96c2d1c3b00c7b591dea1b85d300cb2f7fc205f3aa400c53bffd41b4f90e00c756d618bb99fb400bfab85d938769c100bd859a1268b415e00b50ebd8ca94bf130000000000000000000c7a5c98df720e3200c7b37fa59e8548c0000000000000000000c3edeae3fef39e600c52431ef1ea419e0000000000000000000bd11c3f239c8c5700bf2cc74d0459f0600cfbbaeecfd3ca0e00cb62fdd1a357ef000cf25d15cdc3f6be00c9c066ae592d10200cd4cd4dc358e7b600c7bd0d76882f68800cb318ff5591af3c00c54269a9e2632fd00c75fd639df2e14200bfb7b48feb5f71400bd8e6056084f26e00b51a84533f820a8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,96189,0xc3c943a8dbb8bfb000000000000000000000000000000000000c1228cde1340264000000000000000000000000000000000000b9889d6cc4f934300cbf40273fb2a59e00c781a6f9cd10cd500cb43b6ad03b3b7100c5df5d697c84bfe00c968211ede2894800c3d535e8733fa0400c7471dfc824e29700c14f1ebf8cf8b8900c37c5a5b1c7120a00bb9628ba855ef4100b9b143cfb48aa9600b1022d7b76cbe44000000000000000000000000000000000000c3df0d631f2a572000000000000000000000000000000000000c135428556974d3000000000000000000000000000000000000b9d452f3b8b777800cfb032bed07233800c790e4ccce7eb1100cf17cfbebcdb2fc00c5f338d489e367a00cd3749e0f67783900c3eb24eb8b59c7a00cb1ac0e36b821fd00c1624cffce4557200c748c4fa112da9000bbbce2ad05b3ef000bd76816561467b300b13548ecb07fd13⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1597,96919,0xcbd35485ed9ca1c00c3bc3ecd3d9bd8100cb2c37f1d4f84aa00c3131640c1bf03a00c94a8ec50f5948500c10c61279090a4e00c72652409c74a8000bd74519baf79e7b00c34346a560ea3ad00b7801d30a742bc500b960c79969f3b5000ad272aed9243e04⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨939,118086,0xbf028a65302dfb900bf0d20b0a285d2c00bf1414bbe92eadd00b9d567893d5b45700bb17a0f996f424900bb313a34ac10f633eb1632fabdbcacb000b3b43d56e006a4900b527c9d9ec5cfa600c92f484590835ba00c3676a1a6315b0900c73f9e29cd9ad9700c169d0df3d6cd0300c51ce4dad02ed8100bf18d17753431f900c19737c6a5c21e500bb4178a6a96265800bd5a6205ff0da1400b55752861c83eb700b36c8e08d9fd60500a962b7b6589c85b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨299,115280,0xbb05dda978e84c000bb0fe22a21b89e40000000000000000000b5fed557faa3efc00b73033c9220d1f10000000000000000000add2518a98f568d00b107b5109fb97d800c51ec01c4e4b93f00bf4fe0afa2ca72c00c3356d89a40b8a100bd5acc46ca0b1c700c11c8d88196cd0300bb16e2bbb99656100bdac0f7a3a1634a00b750ce6eb08357c00b99b7c13392598800b18874e27202a3200af7afa233bd058e00a580a2a2f5f608b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,113550,0xb717b8e2c88ce88000000000000000000000000000000000000b32f8d6f928a765000000000000000000000000000000000000ab5ada76e6d939c00c11ab957fe8284000bb4af7c4aa981a800bf3642dd755d21000b95c57b011bb10700bd241a855a3119e00b71fd3c97c2b76300b9c467c6114cb2a00b35f9269960c16d00b5c39f0dd6e165400ad6967586f1f53d00ab9712811d84b7900a160929f312c8e7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,112713,0xbd22afc1d42d47600b752b352dc41fa900bb412564ed3632a00b566de26619b51d00b92fad035e5431000b328bcd454bb62e00b5d0fae673383d900af573dd555d492000b1b4f2ec1d17cd600a90157c1b8833de00a77b80c64f98e83009d019ca2fd34a81⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,113385,0xaf11efcfec804b200af1c6fe8764158900af23555f5dbc79e00a9f2ba86ff7f21700ab29e69aaaa40ba00ab458e64c74ce053ea131a1b58bf17d200a3b11f1aa42e84100a5283918e419d6b00b92fdb58b0cf90600b35e1f696057d4700b74c734804c1e5a00b16e372c8ac90e500b533f4fe69b0c9b00af28082bf0ccf6f00b1c36c2f966594300ab571af9660244300ad78e6a914e678b00a558fa1ddab144f00a3493d924c00ff000994e3e5528092cc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,114297,0xab1983b65ac680000ab23dae42966a490000000000000000000a70c141da18acc100a740729d9d6952f00000000000000000009dc16bd4c27b2c200a1085b8a380dbfa00b53845b039340a500af63cd7eacce9a100b353615dae82cd200ad7205ecb50a7a700b139f295211735900ab2b136a412c65e00add5c0437d4ed3200a7637545592a0e000a9b646e3acf071200a18b0ff42135fa8009f85e1c9539c4020095817e751557b03⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨295,114457,0xa72c9e1ea582ae5000000000000000000000000000000000000a33cd289f13874d0000000000000000000000000000000000009b595ed1e90c8d800b14178e93b0abdf00ab6bae6190801f200af5d915109eddf400a97b137e3c9c6f400ad456025c301e9e00a735291c7c845f700a9ee985374847d400a3700f0deb9b39a00a5df46e9612dec3009d6d5da4cbe9a68009baf5ab601037e400916821e52fd09c7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨319,114536,0xad4f5398c64ed7f00a77897cce2c0a3500ab6c497fe183f3300a58822927f9ebd200a9521c0cfa12fc900a33dd7286b0bdcd00a5fa47cb09cfe21009f6616c9fb42d0800a1cfba2e3a2fba700990498432c3cfff0097981cfbcc12252008d0a9ffc9a1e907⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,115555,0x9f24e76206b5c46009f3026a5580b81f009f3789a9d6bdb0a009b051538b5903f7009b37b80a6fcbf1d009b5492140d3e3893e9146f1556889e800093bf7c19af3bcc8009530694daacf95000a95f32bd3af714600a385fbcbcbe46c100a778ebbd24f6fbb00a18ff95e352a08700a556213922896f3009f3c920043864ee00a1eabbecc374611009b66e0fe2f5fdab009d90e2dbafaf3cf009561c80acfb670a00936a3f7f543bcc6008969a3fbf81614f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨219,116494,0x9b2d38157559c11009b384879bfa263c0000000000000000000971a2f74b2805d0009750e500a803f3a00000000000000000008dea6395026a032009115c37e7780fb500a567de74dbaa1f6009f8bae0c3b3ecd000a37fbef61e5e10f009d93ae7a452b75b00a15c33f9ca0c5d7009b4002629b54fc3009dff216f88c0cbc009775777d3cd95e50099d4e7d2776605000919af53f3f1b16a008fb559e1e067e240085a7a2871c8ec92⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨244,116527,0x97428cff4fce2f8000000000000000000000000000000000000934fd0f4af723ac0000000000000000000000000000000000008b7be6d57df475600a17154c5aebe881009b93e8e55e5109b009f8a91f83e5115800999da544f57327d009d68f227d96d8b200974bb1096ebfb55009b0df1a855e29230093857346e1f2459009702901057cb221008d8421d50102524008be7b0e99179c4900819204fbca6fad9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116424,0x9d809e2c78ac2f50097a2566c54fcf52009b9b3a6d3bec5740095acd147754e48900997800b6c8669f9009356bf1e32de235009715fd7b7bcd864008f7f0545bc60e970091fadeae67b5bad00891fa55c6ee4ce40087c17c962833b04007d27a62060df534⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117008,0x8f39b182aa9ca3b008f454e011873a56008f4d0db27ec7da1008b17b84a389cd00008b4bf59aacfe54c008b697dd0abe5cd6008100a6b22dc26f00083cbc91d95e6f4e008538ed2acf22590009989ab8626a3c630093aa986d4aa32de0097a0c3f1a94f7300091af949067b6a8b009575c58722ac94f008f522f5c61558f60093093c779539951008b7c0d0a44ded6a008daefa789283bbd00856d9712f5e7bfd0081b70e70c42b5c100734d9915be64ef6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117597,0x8b33e3f023a276d008b3f66d2d7ea83200000000000000000008716cb766f57e9a00874fb9a3b48ff8300000000000000000007b8e282c181970e007fcd5f066dde32200958033f1a7bfa60008f9ee4f1d8a5ce9009394f69fa9de78c008da2428dbaf983800916b0c048a8251c008b4755a167f871e008f063889c26fb240087752ccc4c242120089cfa92e2ed19dd008170d15afa85be0007918b6984c2761f0069f38dba08c2549⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117615,0x873575662c27906000000000000000000000000000000000000832b53168251a5a0000000000000000000000000000000000007788f0e63eabcca009175076580fc031008b92c94ae012eb6008f896c0a488d9df00899696722066d95008d619534df2e0c000873ea5724f28643008b0061c5cc09f7000836235a80533a030085c5a0128086bde007d0c634b04fb636006f0758c29fb941000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117894,0x8d6945906f23ae5008785b13a25a215a008b7b550b08eae0c008586e750ff40bcb008950af005ad4a3e00832b9858a32549a0085d5dbd68dd5621007f29debc5d9311000816ba57e57135dd0073c8ab429d010ed0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119674,0x7dc9f0800b664d0007de5a4b2453ec8e007df5545223fc2d200791bc1a5419063e0079813eaca18c7e00079b3359f3840ad8006b1a23beefa0730006f5903aeea204fc006fd850c48b707b100895523410ded7bb00836d97e774cac5a00875e6de3d9b971b00816466bfe885770008528ab0abfb4dba007f00023e32e3048008175d944b8256e60079d2c653920a85a007b9214b97d4a694007111c99cddeacfd0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122389,0x797a6bda153250a007990e392b06923c0000000000000000000739ecf8ce03fe5200752b49741681e03000000000000000000065a90a0028afd6a006b63c49f72b8c6400852ebce0b24c70f007f4144eb54c05a500832f300d6a6cb6c007d302b800ea188e007fefd7bac866e9300799fc22e0e7c7c7007d2e7b71aca8e58007563d4c0108c3d300775b9cff0dec474006d1a523810558700000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124735,0x75372526198a0e90000000000000000000000000000000000006f6a3fa3cab3f7900000000000000000000000000000000000061b649792993ab0007ffd678f32eb1db007b0c07a331416b8007df3d3927f9d5510077f006efc8211dc007b8e257c93f0a69007546cd6c43abd330077da2cd0f281e20007102a3235082e5300732128e664739820067a95003003f6c70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126757,0x7b9aac0bd7e49db0075ad109e148205300798bab68aae2224007384afeca9ff19d007732b56ff50129b006feb4464a70f78600735de7bc95a1528006b456ff3d3322c3006da13c532a46f75005f05fb2489e5f2d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 24513215215876829483392521293093892707739201469738743842929364

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
