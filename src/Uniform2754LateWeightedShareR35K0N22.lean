import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K0N22

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,22,35⟩
def factors := Factors.ofNum 5557 10835 6286

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5544a456909aed00d5544a456909aed00d5544a456909aed00d7544a456909aed00d7544a456909aed00d7544a456909aed00d9544a456909aed00d9544a456909aed00d9544a456909aed00d1a95cd6c34c1a800d1544a456909aed00d3a95cd6c34c1a800d3544a456909aed00d5a95cd6c34c1a800d5544a456909aed00d7a95cd6c34c1a800d7544a456909aed00d9a95cd6c34c1a800d9544a456909aed00dba95cd6c34c1a800d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨914,65538,0xd5ba0e779ae97c500d5baae641a9ab100000000000000000000d71d522e56a35e600d71fa4c6a9a76fc0000000000000000000d73609b3a877ee400d74a499870708ee00d9017db5f08f95100d3f49ec364481c200d957b02ac3254a900d54e3ad6e69d82400d9ca09bdd9eb4c600d5bb1ed3e12ccbb00db2ff5ade45580e00d7212795487b75700db89c949438b97000d7567b3019fdefc00db934eaf732cad000cf2bb8cf12507ba0000000000000000000d922d4bb557247500d9233e7deff42bc0000000000000000000d9774215514d87500d97a5483795a30b0000000000000000000d9971a54d7dceb400d9b1e2b6d7b9eb000d7738ecc50e086000d7498cd6017d9b700d7efe5db934b9e100d7b7eb8827c628900d94a4d12823f36700d92388d91b3992b00d9b5c5edbba55d500d97c541df1bc6e100db199324d34fe0400d9c2036e87a340c00db0bc228fd7a43200d14a32af529f16d⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨1069,65538,0xd70c8a4e86dd54a000000000000000000000000000000000000d5d09775f539784000000000000000000000000000000000000d36614dd1c2031400db103d73d409e9f00d5f41c951fda93a00db2640a59e110c800d70c4c199a1560300db30291b5300d4200d70d53812b21e3000db1fe42ebc790b800d5d8227222b349e00d9a3e52a19d372400d3b7c921ad100c600d33097e0602ab1500c9b55637dbb4a8f000000000000000000000000000000000000d96153678c490e9000000000000000000000000000000000000d9316d43e908e8f000000000000000000000000000000000000d5d4102ba631c8f00d98da95c63de34d00d9493789bdefb2e00d9ae7816ca13a3000d96123f35b1e3d300d9bdca20333e60200d9625d83df3d1b300d9a73863664b24400d9366a41a5ebd4700d9346c7b4167e4e00d72010589b2243700d1a643d140afd6000cd1793081582d3c⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨532,69965,0xd98514f45f9ba8a00d92eef915551f6b00d9628e64b4bccf200d90e2dec33f9d9900d9292e53aaf398a00d7a906a7f30b9ac00d7b0589c9d7a29200d70aa6a774911a400d5b681428a936f100d3336be51ac18ec00cd50c6f7141b04300c7553ea92c30cf5⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨561,78293,0xd551e660775725a00d5596b7f02ca9dd00d55e5bdc043cf3600d32022da0ae3acb00d345d79d80313bf00d35b53a0d153e752ac9c1416cf78868c00cdcd7e677a44aaa00cf45e94fd6926f900db96e99902ccd8a00d754909267a589f00db472ae0e5e874d00d70ad930ed2ba6900d9d78654ac5e83400d561b942fe2104400d91d8913d0711a900d368f5bd3bdf54b00d5ca42a7428f7c100cf802720345cf7300cbcc42a7aea7bea00c36688c841ebc0400d552bcf082932a100d55a420f0e06a2500d55f326c0f78f7c00d321285916b250900d346dd1c8bffdfd00d35c591fdd228b52ac9d690760c7edfc00cdd0acf4bbfd26400cf478096776ead500db2ea270fd7143900d7553f56262d56b00d9e8f4d48d65d1100d70b69eac0916e400d961d3e2d4cc76f00d5628fd3095d08b00d7af950630c380100d369fb3c47adf8800d55e404b8948ad300cf81be66d53935000cb506bde264820e00c36a2bdc349b73e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨792,84289,0xd1de6fcc27b164b00d1e91e91ec02cc00000000000000000000cf7c1d90a53b6aa00cfac5e4971ebc840000000000000000000c73bbd0f3d2812400cb044e4fd5279c900d95ecead62caec700d51d766d3f2c9ef00d9055de88ae6b1900d39cfd89720272600d759c2b6c4364dd00d1f085fe2e002d800d580b929a2bb8e000cfcc5ea42da3a9500d32009cbf5e4cb200cb9b2cf6838cfe200c90304905ece07e00bf7dbd1c22ebd5c0000000000000000000d1e0fc913d6d44700d1ebb04d36b99cc0000000000000000000cf7ecd8302a157100cfaf2332aa7b37c0000000000000000000c749d70973f7e5c00cb07a4c5eaab7aa00d90640fedfab5da00d51eb6c66d952e900d788d3bfd60681300d39eea26790cb0900d704d748f38170200d1f31b1adae36fa00d52419053e0239500cfcf30db037ebfb00d1b91e15612a38000cb9ed03309c03b500c787f8165a724e300bf81be9c9fafa74⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨840,88094,0xcf380a7d6ee8cf2000000000000000000000000000000000000cbe26729e269124000000000000000000000000000000000000c3ea178280a801c00d5ff99cb773c92000d1991a69566dafa00d56c0ea86f04dee00d119e55e144ad1600d3c811245f95c9100cf3dee8058ed84d00d1db6261cdefea600cd0c311edcb752700cf40a74cd96995300c7560a31dd9cc8400c511ee59a4d8b6400bb3ba16a8b8e7d1000000000000000000000000000000000000cf3ab5b3bc0e835000000000000000000000000000000000000cbe79d2f4ba43e8000000000000000000000000000000000000c3ff7d976333fd000d57fa62e4d0854a00d19c06ffefe93c700d5128807572d20700d11c0a1fe8ee7cd00d35947bf7576f4c00cf409fd75456b5f00d16a61ffbad4b4500cd0ee527e426ba900cdedcc71c061a5900c75bd7a61b21bad00c3a33ce94bade3c00bb41b60c6e11209⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨915,91053,0xd1f78a0df0fd33100cf0b0751273cb1f00d15b66b863b7b9e00cd6153f468f367800cf9f08392c021d400cb752f26ee88c5e00cd9255470b707f600c9139c9dd6a665f00c9d01b51af0f21900c17dbe73cdcb89100bf6b7a8a2cdf4b200b55cb1b4e4e4db1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨790,94220,0xc7674b08dc0c31f00c7747fa5a3c76aa00c77d2befc370f9700c36fbfe36d56e8e00c3bdb22d2e997a800c3ea1bdb8d2b59c00b9855d376b5579600bd36e8c5a37948f00bdad14aff75324000cf93c191cbcf99600cb3a1f8692a7ec200cf09d169d89eb9300c98c444e1e1031900cd2910005e91fd800c783149adf841fa00cb023e6cbaaa75f00c5032553251a01700c5cff975bcda55000bdf5671c803886200bb53214dd4ec81500b1bd686be6804ea00c769b4ce3a7395c00c776e96b022ece800c77f95b521d85d500c373bf6a0c0ab2000c3c1b1b3cd4d43c00c3ee1b622bdf22f2ab9a4ad56108396e00bd3bee63e005cd700bdb21a4e33dfa8800cfa33a38bb76bae00cb3bb9e618dc54900cf15fad646585d400c98e671e3aef95500cd389f0e070387600c7857e603deb83700cb13820ae10387100c50525167473e6100c7023e8a279567800bdfa6cbabcc50aa00bb71cc75ba66ef000b1c6e244a096600⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨698,97116,0xc3673260a8f38a500c3748b0d3e351190000000000000000000bf6dfc6e445fee800bfbf77004cca4d50000000000000000000b712ed31871129c00b96ef9903a7622000cbb3e177f11fc1e00c74ed541ed64a9600cb160711195077400c598333ed97888c00c92bc7258446cb800c37ddb6ce04279900c5febe53cff78e400bff60665f9ab6a100c1fbb24cbae641400bb177505b505acd00b78cc32ee6380f000adf523170f5e0300000000000000000000c37198da0290c4900c37effcfc91769e0000000000000000000bf7e879ec1e03db00bfd0543f44ee659000000000000000002ab763fdd2585bcf300b989d8a0a54fc8100cf8d399d1a117d100c75651b920c41b200cdfabdf1523b80e00c5a1e4c5c3ca13000cd1131404487b4300c38859eb0a0cf6500c9d172dac92a0e200c1038bdb739318a00c5ceac00c4e30da00bb255dbac8ef1c900bb69936fa1755e500af114446639db3f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1305,98751,0xbf6bf382113fbcc000000000000000000000000000000000000bb98817832e417e000000000000000000000000000000000000b39e0a0ec780eb600c7bc06c483a69ed00c352ac0ed2cf54a00c716ce5cb92525c00c19672c6038f27000c528854713a967700bf76e97d018e26400c1f89942a5b1bce00bbe59f4ad6a269d00bf0676df080311d00b5ebe2a12c8058700b392fac03b9ed0600a9ba74a49997ad3000000000000000000000000000000000000bf8006d792ebd46000000000000000000000000000000000000bbb9cc4515b5e0e000000000000000000000000000000000000b5186ee3d5d7df100cb94a5fade29bbe00c36129ebab8e78800c9fc292f50138cf00c1a9385b511b66200c90e395541ff05500bf8b2c71b70da6c00c5cbd94b2897f5b00bd03fe3b48f620b00c1de6038910258300b716c353a2f13d900b76f3ddb67553ee00ab253179263cd70⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1662,99547,0xc7915a38fb5fedd00bf65a166384072a00c5f3e3660c48fc900bdac1089f3fb20d00c506fd2887fdb9d00bb8a429fda7876b00c1b6e771a2e4c6a00b7ef8f91aacc49f00bdb1e07b5179b0900b1a9af5c6240b0e00b34057789163b8600a5c46023533e446⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨988,126068,0xb98823b8877680300b9998f04d07082700b9a4ffc217f198400b53618bfe7075f600b576965748946fc00b59b5547e629cd92aab36668aa1fde3800add2293afed423c00af4277f5de3168f00c52db51196377d100bf45b103755f64c00c3288dc52535fef00bd305cc48ef693a00bfe615a717b5fc700b9accb16b4da63c00bd397fcfbc97c9400b5b2a6966d0c0b800b7cc9808c1e8dc500af792cc214d9ac100ad313ffe68dd34100a30447900c5e5a9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨255,123146,0xb571daaa7f3d67a00b581914bff64f5c0000000000000000000b13842b7ab2b3fa00b17c242b464fee60000000000000000000a78a6ac93063c5b00ab0aff9cf1b981d00c1093822a60552300bb1aa7862ce9f7900bf0ae5e4c68c9b400b90f03f4abc552f00bbc3f8f3122934d00b58c9091dfc258c00b9342776a8b17f300b1a994546bab1e200b501fb47a90b73a00ab9bca6d2494df100a931d7bcff58b06009f133372de6ac9a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨296,121196,0xb1710472f471ef6000000000000000000000000000000000000ad5cf357ec61059000000000000000000000000000000000000a51bfd61d3158ee00bbe46bb8e31ff0a00b70260a7b078a5300b9f04ebe50b1e3c00b3f9cda0bc3345f00b7af14f94b9dcb700b17d1620227698900b52f9c6043d487e00ad9d9234945f66d00b10aaa0ec6f50c200a75e93f3425616400a5399aa9ba830100099d2f9623f4c855⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨336,120163,0xb7cdb2759d3136500b1eae228c0bb73f00b5dcd4491ae07ec00afe4694486160d600b3a0aa49004749f00ad6db7ec6a880a500b122601e691241900a97492f95a3e08600abdecef22323f5100a198c66021b4aef00a10cf4ef1489cb700950ae692c01914c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨270,120804,0xa936fffa251b69400a943f0f56dc69e500a94c70d48b160ea00a3e81b4a1c4687100a528bcd30c2a6c400a546c1a2a7a6cc42a998cf51e9ef88e4009d464edd5852161009dc4d8e424ab8c500b3bfe0c0a348b3d00add750550e562d500b1ca2f80264dc0f00abcb0d20841dc3e00af87ae502bd2d9400a9523b3ca91b1b500ad0385852969b5a00a559ce240e6901400a76d4508404408d009f0925270b85776009b8bc2ff64dbb5300915c41558b542d7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨218,121787,0xa52705d7f6f1a6000a53326d2938ffaf00000000000000000009fdbbc0a6165fbe00a12493d86e0c6cc000000000000000002a9713365f7de158a00997a1e7fdebdb9400afa9f50a76b10bd00a9bbd0191fbe15100adb0af541f8854b00a7ad7f962d9004a00ab70e743a5a795300a53ba1b527e2d4100a7f2283b93dd3a800a14939b9cfd5aae00a38b25f395a2a43009b23337f4e50c740097c0444df6e71c8008d817ad396f5746⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨259,122043,0xa1229183f6c88140000000000000000000000000000000000009d04fc7c1d40d1700000000000000000000000000000000000093951142f6c497900ab94235054be76900a5a2840c65c4d3600a99a5ce5cd502aa00a3957b507de311900a75f90532da521800a12c08d8fa01a1c00a3e24839f415bbc009d385dd3704c026009f9375e727c09d70095f3d6bf3146cb00093d1a086213e89c00894b8d250def3b2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨301,122179,0xa7832a09d9303ce00a18e47bc6076da200a5889b3c72b8e1b009f81591fefecd1700a34f58e18aa119b009d1b3bdad85c780009fc5750578fa1920099149f4d70da6a3009b6841424845954009125e8cbaa0b982008f90af6477ca29600837ec81604651ba⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨234,123280,0x97da421a31c4f930097ee4da2f9afa0d0097fb77e1af054a60093698bea13c39ce0093b7c75cb0a13b00093e45aba81ce4c92a892361c1e269ea3008bd80ef5f260805008d4702cd29f9c9300a373c86b367d934009d7a421a1f4f96b00a1744e5206607d3009b68367b0758d74009f36880ec3551ef0099023800e1d849b009b902218131736800950051fc7b541f10097120bbbbe445eb008d7eb148a40850b008b27d4337695c53007ff7b7775aea7b7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨182,124274,0x93be7ffc00a72bf0093d11d34f6ac5e700000000000000000008f5fb84ad359e4c008fb0e45b6712e35000000000000000002a859742405a7bb31008912dc4fed8ed1b009f5cc190c458acd00995fa216731472a009d5b049a0d7d06500974d1bd6957bbb9009b2156997a470950093de21a9267152000977dd651fa6bd12008fe7449e56d448700932824082ddee680089a601bbe65cad80087506fcc3a5c1c7007d1909dae0e96ec⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨219,124342,0x8fb614297ea8f940000000000000000000000000000000000008b81edf152bccac000000000000000000000000000000000000832ceabc9e0c6ac009b4712e6283e4f700954846343a5c929009945ee76b95645e0093380710c9d3c9f009711d2d62e01ffb008fc481f59f5667c0093706719e04856d008bce199b27239ff008f2e9060d7270a000856ce52544b86890083600c0cf888dc50077eab158ddf2ce0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨249,124263,0x9736b9ab8ff2b6b00913657a70d582b2009535d4200186b52008f273532596009400930428dfa6790ab008baa82e45e7737d008f5a0e784a2694200879a2e1ca5199f0008b0f3ed505138ba007fb71dc64624ed1007f33e5c84af469e007325d9f51d64793⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨161,125161,0x8765eda2e982f9b00877505547ece9e500877eeee4c068ce700830eda0e376a78a008348da92830212f008369e70dfa10e932a77c47d77c4294f5007b650b1c38d5ade007becf997149d418009328c6e4342b027008d25c50d41201fd009124cf12b46f8bd008b13a35665860eb008de16b96a879b7c008785afb7f4ca2af008b323a12a19f70500837edfc5f56a3c10085a18326c946fff007d2015465562ac30079d784008277d14006f9108f3ea982d0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨119,125917,0x8352990aacf8276008360a1ed174eb2d00000000000000000007f0a3ccbfbd89f4007f46a4bd11f7c18000000000000000002a7541be28d7affe60077a4861ef47a239008f1566af6518cf9008910d2e582de4dc008d10892a74858b50085fe7fc7c93c9730089c1269d8e6e22f00836a7270e09546000872594ca3c00865007f6f19c74d9689d0081c672c28374640007940995ea67f7b0007710ab239a91ad2006bc362c99b83e38⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨162,125743,0x7f4e4b6bc63df290000000000000000000000000000000000007b269ff82ae9f0900000000000000000000000000000000000071de59e06d2b5a7008b03ef0621216b50083fe257af8bed90008900465517213a30081dfed7a28b2f930085aa945af370928007f593451a91349400831cff47b3b3019007b5f89a502c211f007dd3e82cfb7b9e10075193a444cb462f00731e77ef0ed913900678d3821521dc09⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,125450,0x85ee8ade2364672007fe3ea1f7620caa0083e8b9706e606e0007dc86dbd6d63ec100819757724d0e03c007b47cd09a6423d7007f0da9a3706ace400773b93224e828070079a7a4a3cc4ab14006f5da4f8bb68ecd006dea0d0f65af94f0061e5d146e4114e8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,125982,0x7713da87e5feaed00771ef5685fd218d0077265e99ce7f88b0071a60ce8d6b4fcb0071fc21bdc3553b500731665cf0ea916b00670f12296787d8d006b0d3801e6e3097006b7226367372a450081d325681b48757007bc78afdfe04b60007fc97b798afdc330079a8524c6a2c57a007d762d83273ee5d00772b46fb4349e810079da65d3593ce70007325b064c44a8c900754433e15a2c598006bb229f9c383843006783cde273f659b005777276c22dca20⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,126489,0x71fabfdcd48fa58007307d800b60103200000000000000000006d872eb837379ac006de20751c9f8b15000000000000000000061943c5c7aa65de00670b852fe682f71007da88f07c5aa55900779cb77465cb125007b9e75ba7efdaa800757fa5559647da6007953a1c95fcac2300730f12a8dfe26f90075b8470c8c6e2df006f0ef01cb85205f00714c9ea4373f9720067b192d2fbb0201005d6750735629646004da11bf2b66b078⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,126356,0x6de020cf451f116000000000000000000000000000000000000699144782342a990000000000000000000000000000000000005d8d9a83e2d2ea500798115ead07f39200737681ef514f73a007778c18aee558a300715d4680dbd5a1c007536689890a0a0c006df00d02f55d0780071968662d30aaff0069e646a07dd007b006d3ae9a57b94fd400633708a5fc29b1f0051e30be4844a1d600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,126398,0x755e0c50e832c50006f5461ff426ce14007355dcfd2a0d55d006d3c7a2a070921800711773a3517ecf70069ba2642eb6132c006d631fe1d77ad730065854b4b213f4be0067eca6f5308bff80059ce167582d61840000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,127911,0x654273363a395f3006556e4a0570052600656277cd76e31cf005f6a7bde56ddd8c005fef1f264083e1900611835fc450121c00511d7cc9468f9a400555d1bb704875f80055ddeb7ec1e1410007138c17b918c43d006b2e89c03712b4d006f2beebc4dee0a100691284a4c94365c006bd63e3c745098500656a5ad9cd7e2af0069100d7f871074f00612cd66d38fef6600630875d0c43e85b0057150948508713d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,130287,0x61032be8ec3b13000611358d05cd5bd500000000000000000005b00254b6d5561d005b77875382851f300000000000000000004bae151e725a185005167fd5201ff941006d098d2381bfae90065fd96a5014f53c0069f2ef2969093610063c39255d76c9cf00677c6fd609bc8a200611e0b53d586f7d0063ae1e96d01fc3b005bc0fc5878dd3eb005dbdc5d27af273d00531dabcf928895d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,132347,0x5ba04d022c998d600000000000000000000000000000000000055b0c5e0e33849e00000000000000000000000000000000000047bb7cd58b5892c0067aff3f57d2985500619b90328a4c37300658eeeb92447b01005f65c0f2f72e1290063296bb44236e2d005bb65fa0a12b85b005f48e42b5c2eab700573c653d110b94900596949badb2f9db004dae5bf5f52a9180000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,134287,0x63528ffeee43bc4005d4079819aa9fa20061336ee879d9a4f005b110991b43a06b005dbe5bf5de99100005740a31fa6b80e60059d81480335399d00517c55fbccfce5e0053fea76f437606b00450916f2caab3df0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling20 : ℕ := 1113111845839691167045340624953755867020707436135437137137
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 1276546292530982495589473368119812951027604797263049669386
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 1455866638127714467558646862631143417619836037932902810999
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

#print axioms bound20
end Fast.ShareR35K0N22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
