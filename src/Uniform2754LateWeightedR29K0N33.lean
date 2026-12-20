import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,29⟩
def factors := Factors.ofNum 5314 9934 5998

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d537fe28a024ce1000000000000000000000000000000000000d737fe28a024ce1000000000000000000000000000000000000d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨543,65538,0xd759dd0205babb900d731dcc7f5b581300d7cd98ca08f9d4400d7984c717debe1d00d933752c984272500d90e8e162638ba900d9979bff6f020b500d9610b1d0b82e8400db069678942354a00d9a2e2f45dc629200d9f93b3fe5c566b00d1deabaa42ae3de⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨387,65538,0xd94bc32c2ad9a8300d94e27e68c6567600d94fba52a58546d00d9109bb184db50800d91d16bc4a4aa1f00d924333a15b5c9500d3127d193e40bee00d57827cd935b38400d5f9d3247eaa2f700dd53b5caefa052d00d93809cb3b93df700dd6f6ad528ba11400d94f10465506d0f00dd7c4235055c14a00d950cc7d8ca92e400dd6909acb176ca900d928b67208cee7700dd0ac5aeb88c88a00d724977bba37da200d5ea8e2eab69a7600cd3862bed74692600d94ceae14a3bb3300d94f4f9babc772600d950e207c4e751c00d911b8d7c213b1700d91e33e2878302e00d925506052ee2a200d3194092a8d43f000d57b898a48a4f8400d5fd34e133f3ef700dbc6f085c7a860f00d939053bc31bc7600dbecc7913861f8600d950276fdec647f00dbfee904decfd5800d951f432ac0b39300dbe682367a9fcac00d929d398460748700db676a2b9d591e900d726485a14dcba200d538af3f22ba4b500cd3fd327e69e04a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨330,69740,0xd79dbb212c1e54100d7a206047f434de0000000000000000000d5eaf10718db80100d7048fa309fd06b0000000000000000000cfac7d561a13b7b00d1e10a13c00a60d00dd527c2d2644fb900d9277fa8f1a68dc00dd34cfeb0a5a2f600d909029cf91e14e00dd03eb54371af2d00d7a4f7d039df1cd00db7dd441dcd257c00d70e5d954510a1300d9912804365e70100d35d201cf5ddbb900d1a310b9550fca100c93916da3cd4f1b0000000000000000000d7a0bebc603b39f00d7a50d0afdfb7850000000000000000000d5eecb01447a22d00d706880e46b03b80000000000000000000cfb161dd15c312e00d1e48700a692e0400dbc9f83fe583ac200d9297b2d7702fe700dba336b2658302f00d90ad825876606200db6201027a5e10e00d7a8012b0d1e9f400db054999d5c7cc000d7105d4156855d900d9135e6fe7bd74000d35f302ce8ee45300d11878615c2983b00c9272a792311bbe⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨313,77724,0xd56f715b30df96a000000000000000000000000000000000000d370048fa0f2424000000000000000000000000000000000000cd660e68060026800db9c062c5819d1500d75a0219e83ab2400db4ead38c4b575200d7125593a41d1ee00d9ea98209afa34300d5738df54e8e39600d931f63ea2937d400d38756fd43a0bce00d702baf0f0fe86d00cf5dbb0fe89334a00cdc9e39fc1911fc00c52633257d04245000000000000000000000000000000000000d572fcc2d8536ed000000000000000000000000000000000000d3730c544ccd6a6000000000000000000000000000000000000cd64032dbedd85300db18cee341f95d700d75d77fea36843e00d9ca3a05491fd4400d7150f5ee909c4600d951218aefc4b2500d577201ed9d557a00d7a70b534f44e8e00d38a800b3b7c23400d567ce223dbf71e00cf5d86e91c7923200cd386566f3a20d800c5170460d3ad7c7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨491,83755,0xd7fb2532408b3c700d5314c4dfc7c85e00d77e5432b06343900d3bc23c0c05db9500d5fe0322238e78700d30b147e6a126d600d51adc3a76d3e0200cfda0f27c1dfcfb00d18e17cd706fc0b00cb120fee09b15cf00c929905d22ae8b800bfafeaa709cef99⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨547,88671,0xcf320c0cee6a6fe00cf3b7f7bc91aafa00cf41b47f7967b8f00cb7f61d0a24e7eb00cbc26ac0f3aea7d00cbe89cd28ebd70c40c349cb08e9d886900c5d208d7cddffaa00c73ddaecb19be7500d7146d25a038b5500d1b8eba3f11b3a800d584ffc51d4dd4f00d12b3f8cb5a4c4400d3dacccb0ccacae00cf45ef1533bc22000d1d1c8813c2f21700cd006cd130fd87100cf0b180ab2ea02900c771c6d4488e97100c5556266bb1dc4800bbeb885f0ce3aab00cf34a29b32964b000cf3e160a0d468ac00cf444b0dbd9394000cb843deb68971de00cbc746dbb9f747000cbed78ed55060ff40c366108be1b39af00c5db3ae58c255d400c74273f390be98b00d70c8936b99f6bc00d1bbf3f18c2c2e700d57c3fbeb9e7c0300d12d5fcf7d6acb500d3d2a3b815fc7ef00cf4885a377e7fd100d1cec1cca37592200cd02dade9421d6b00cf107a3d194ed4a00c7765fdb27b148600c55564b4e859fda00bd00e3097126597⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,92342,0xcb6225867e094e100cb6cd44e09e12150000000000000000000c7c012c1942318b00c905c364fee96810000000000000000000bfe7dac0a1bb94f00c320dbe5b78b95400d3606e6b95e2fa300cf147bb7cbe50b900d1dbe85dc14dc3c00cd675869a53119300d115e3c81aa979d00cb744402cad88b000cf0953374c73d9300c91eee7cc8c3c4400cb451199477204800c3ac8164cee334800c18b3c57ba9fb2000b919771a0e943720000000000000000000cb686c3515ea1c000cb732a4ef30101e0000000000000000000c7cb153d92def5700c90b7681c5b6d250000000000000000000c10deb6330a9e9c00c32c91fb50fe0af00d3575aebf4f81bb00cf18866db31245200d1d2a69d26c8bdb00cd6cdb9c37c94ca00d111cc2a784292400cb7aa473f399a2d00cf07ae934331c7e00c924c13ee6a797200cb4806245444df400c3b9155bb75aa1600c18dfb5b140078d00b9261f345a38c1e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨654,94236,0xc79a66148816e6c000000000000000000000000000000000000c51620881e12ed3000000000000000000000000000000000000bd837c2fa7264d400cfa052ecfcf96c700cb43dec8732b5dd00cf13c43f64ddf4600c99d00de98495a500cd3c7306243b6ec00c7a438d03a97d7e00cb2b39a2348d63500c53c9c3efc11a0200c76f6f88146c26a00bf9509b4c9784be00bdb7d85c97c7ffd00b50a8727ee55378000000000000000000000000000000000000c7a5fe1592ae903000000000000000000000000000000000000c5206d49da65f37000000000000000000000000000000000000bdae34b0f52af7800cf9630302dfc52100cb4b7ccdae2066700cf0ec57b2f0811200c9a747eac8f41ab00cd380fcbc8ef9d100c7aff03786902d100cb294dc509e207300c547547ff87c14800c771a43a6a506ea00bfab6603d53bf8b00bdbc4a65dcc4e0c00b5203659e82c471⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨871,95252,0xcf96717921914b100c782282c05dcdfb00cf0a1d57e56d9e500c5e782f7350305000cd2c6112af1968400c3e8659567e194900cb138be340f100300c15cf72a7889c4a00c7389be08b6d14f00bb5c071fd092c4a00bd6319e107fa45000aff569e57f907b0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1238,96266,0xbfe09201f422ebd00bff1da4fcca292400bffd34116e92abc00bd0f62659b9de8800bd40baf1cd0129a00bd5cd8cc3e993fa40b5129db1e67dfd200b737fec8956428000b7a3bacf659784300c916288cf44642100c3acf8086d9aa6900c76789ae8123b3100c309dd46770c65300c58d2a56f91d09a00c10277dec72238100c35f5ae8db8d71400bd6eb04c2441de700bf6f65413a70da400b7e5aa041692e8200b700aa58cd2fd7400ad6090347f8163800bfe09201f422ebd00bff1da4fcca292400bffd34116e92abc00bd0f62659b9de8800bd40baf1cd0129a00bd5cd8cc3e993fa40b5129db1e67dfd200b737fec8956428000b7a3bacf659784300c916288cf44642100c3acf8086d9aa6900c76789ae8123b3100c309dd46770c65300c58d2a56f91d09a00c10277dec72238100c35f5ae8db8d71400bd6eb04c2441de700bf6f65413a70da400b7e5aa041692e8200b700aa58cd2fd7400ad6090347f81638⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨524,97091,0xbd03bcbf4e0e7da00bd0c972465d72f30000000000000000000b9344883ab504d000b96af52b2e177550000000000000000000b172d15dc46ed0900b385f32fb47c52800c52b79e2811954f00bfcc25132e961a600c3802e23d2b3a7b00bf1b37c7e5561f500c1a7218f8f2425b00bd12c44501c8dbe00bf7d6455aeb1a1500b98f75e896b2a1f00bbba723b5bca48100b51d28b9064b95700b31e66a26f9494d00a988802b630bb2b0000000000000000000bd03bcbf4e0e7da00bd0c972465d72f30000000000000000000b9344883ab504d000b96af52b2e177550000000000000000000b172d15dc46ed0900b385f32fb47c52800c52b79e2811954f00bfcc25132e961a600c3802e23d2b3a7b00bf1b37c7e5561f500c1a7218f8f2425b00bd12c44501c8dbe00bf7d6455aeb1a1500b98f75e896b2a1f00bbba723b5bca48100b51d28b9064b95700b31e66a26f9494d00a988802b630bb2b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨562,97085,0xb92208460f4a92c000000000000000000000000000000000000b57a72e6f400832000000000000000000000000000000000000af1aa08e8dd4cf400c140559893a3b1300bbec335cd3fe56200bf9bb771639416200bb2ffb18e0c3c7e00bdc893f6a20a60f00b929a42b1ce64d500bba1c6fb0bfa34d00b5b162b9fee146400b7f26f62903587a00b1122dbb979f0d700af3ae6efe2f109700a5812127c28c0f0000000000000000000000000000000000000b92208460f4a92c000000000000000000000000000000000000b57a72e6f400832000000000000000000000000000000000000af1aa08e8dd4cf400c140559893a3b1300bbec335cd3fe56200bf9bb771639416200bb2ffb18e0c3c7e00bdc893f6a20a60f00b929a42b1ce64d500bba1c6fb0bfa34d00b5b162b9fee146400b7f26f62903587a00b1122dbb979f0d700af3ae6efe2f109700a5812127c28c0f0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨749,96921,0xbd58a766938e2ac00b908f96dba7889400bbbb7d32618155f00b7478ee406c3aaa00b9eafeb087acc1100b53eee56b3622bb00b7baa639edb5ab100b1b8d0aeafecced00b3f248afbe73ca000abac1a1895821b300ab24f4ba39e67b200a12fd156896b6ec⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨398,118187,0xb32dd1bd923388f00b33a2430e23d2cf00b3423bf19b5389d00af0cbece6063df300af413441580c14e00af5f182c108630440a55a162f518f87b00a7d8831f1f4476200a942387e3d743cd00bd681133955f2d600b7a5a24ba78047f00bb7ad71be0d8ba900b5a7ad79d34dfda00b950d3d269fffcd00b347bf6a43fe44200b5ddf2a24be06d500af720fcddf8858400b18b66eb92454c300a976d4eb3b32f4e00a7701c2d4f761fd009d796e684e0c168⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,115489,0xaf2e38acb238ce900af39e6d39f068c90000000000000000000ab201baa25b4b0a00ab58a5bfecd57610000000000000000000a1f4ba4b3ae79a500a5215d817a4cd3200b94e9b2e0a3be3200b3881ace249560000b7682a97976d8fe00b1938927711227000b549866ecd8c1d500af4210d371055ca00b1ea7d4c88900ae00ab7e72a7c2a0d4b00adcc3951785feea00a5aee4bafb91dd400a3a76cbee7f7d9b0099b1d80aaab16c8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,113908,0xab3f3cbb4c3ff23000000000000000000000000000000000000a7543ec372e7ff50000000000000000000000000000000000009f7fcf4d500ae3500b5474fe5184644900af7f202c6ab215e00b365c9cc59ef2c100ad914f2e2b0219600b14ea4d63cd5fc800ab48a37ba574f3200af007a4bfd282f900a78b7e9b02a395d00a9f7f03cbebf19200a190bf3ccab5ffa009fd43dd2d31347200959736cf692d601⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,113102,0xb14d2b21291c4b500ab8438f2c1c4f1d00af6ea4807e3c8f700a9997650363a20500ad58bd2af559e1400a75020f2b816c3500ab060ade28551f500a3811a0413ee16000a5e94efef84c051009d218849d55570b009bbd5aaad396894009134bd9f4e77354⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,113662,0xa335ad7546edcf900a341926423f730200a34962375357195009f1a44a55059169009f50b952319077d009f6fc08715808c840956ef093207ac5e0097f2379d7876379009952bc44878b8ca00ad59635be19129c00a78e62aa72d804500ab78f3fa873017f00a59f85e127eb15000a95c168af21264b00a34eb4aef6de34e00a5fcddef3c35884009f83710072c992300a1aa02ac5a5226c0099899677df666a4009790ca19907888d008d9f60f588f4f6e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨243,114358,0x9f3f4a8aa628f7e009f4afd6f501583700000000000000000009b3282a864e44ee009b6d774e77505dd00000000000000000009312e47493ccd25009535d9a6cab6fe900a96112c16032b3000a39357c8d67261900a77f9ff25fbb56e00a1a35c11e7bfcb600a562ea616d1672c009f5328d4823127b00a30a016659f0017009b94df7754f2a3a009df42de6f884cb90095c9eee86c7748e0093e376dcce16dea0089e7248ded63d7c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,114286,0x9b57255dd0ac165000000000000000000000000000000000000976e02dad174d070000000000000000000000000000000000008faa978e16d536700a56b06d52466a5b009f9c6b73ec109ba00a38b88711c9dac5009daed667d18782400a171463719e1dbb009b60d2d90d15a2a009f1a2f2cfc0ea5f0097a7ee751ab4adc009b14c6535cc12c80091b1b9aa6770bea00910e3a7b8337a470085cf8e2c740cdaa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114152,0xa17b93dbec88b65009bacb0ad8099bef009f9dff07d674aa90099c05ba24a5102c009d82673f44ba56600976e0e707cbf624009b23e21429240f70093a2a9cb875b4a200971054deab3ca3e008d437ca08d21d24008bf369b3881ee380081572c0a4351041⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114716,0x93505244640402700935cb8ead6d681a009364ff84ef5af01008f32e6ab4b95fd1008f6c0076090c3db008f8c4833711d3ac008522603589c9786008902f95ae8710800089605a8d82c38c2009d85e226d5eef650097b6b8b2e1d8f05009ba5146179d5c450095c4e49a504baa700998180129880c0600936a7a861a0e58f0097177f5897614a2008fa0918f46cc52e0091d110ed14c87c900899b945084fbeec0085eb96d8100a009007788d20b9a3e97a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115298,0x8f4b0be20de725d008f575e9747b271800000000000000000008b32c5a5dd4a94d008b711687716596e00000000000000000007fc34ecc39bf89e008503ff0f3b3ad4d00997db6713a495060093ac0b23296feb300979a6df5b6eab4e0091b8464d61cb7370095778d360a07d42008f5fdc6aa1072080093150e98f572212008b9a13f6dc8d068008df542c56925a7a00859f6b3edc1f247007d3e4ae1f89ed44006f296a1a1c17162⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115324,0x8b4d8b384c7fdc80000000000000000000000000000000000008749ef8d0a6d8d10000000000000000000000000000000000007bbd7a2c02aaa5b009573b7798ccfad1008fa0c6c9c31ad5900938fe0a3eec3969008dad30f6e46159a00916ebdb40872334008b57669c157d650008f0f83c5d8bb0ed00878616f7396d6e90089eb06a8a0e32b600812e80469ed8ce000732e1e42a98c0ec00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115613,0x9168f6636dc0fd7008b9448815c4f4d2008f8286b736bf4a000899da3a35d73d82008d5e010b897d8c10087438debcc3ca720089f285dd3030128008348a7cbddff11700858a040c24b87cd007902dce1ac6ee4a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117377,0x81ef7669ff335d6008306b0e4f49279d00830f29469762752007d396765a90fa21007da9619c5b56c4d007de08286755567e006f3fdc98c869d1b007387248fb50cd0f00750bbb674d7f147008d559bec5f1825100877c1b638f80968008b65cf758cc52d2008579dff4fd451da008934f6e5964b2ee008314eec44f81deb00858d3e0ec00cb1b007f01ab313d8d670007fb43e06faec52000753664986514a6b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120060,0x7d99e288e63d9e8007db22c406f57864000000000000000000077cad38129708cd00794ad14da0a618f000000000000000000069e1dde654b0ff0006f935591aaec0bb00892faf3b8d7be1e00834e94eb074b6220087360d8b2d2838c008142f6d1f620b96008502871a2955dcc007dc23f61c3c5ffe008141b866ff2f4f700798938fc220d84e007b798f535fab74800714011488e8c7c50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122377,0x79515917e4b745800000000000000000000000000000000000073913f25f35a1b800000000000000000000000000000000000065f0e2cff6bdb8a0083ffae37ef29b9a007f177eb2a062df10081ffc3b48b86489007d07a47abaf755f007f9fa20b95a8f4a00796249c63e0c546007bf8dd1d38e045400751e32716c1a4e600773a69a73ba0ae8006be22d4575095e00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124366,0x7f9cfa39340c2fd0079bfeb84ad63dcd007d959128da9e79900779da2045fef1f8007b408820f8b4e4000750a998626c8939007774fd8d0902113006f68cbfc4dcc3450071c60e737de1b1700632902055daf9320000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 112589674586315096513233251987896634042512244127695348617571476

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
