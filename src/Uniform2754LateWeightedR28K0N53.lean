import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,53,28⟩
def factors := Factors.ofNum 4808 7882 5322

private def p28 : Recipe := ⟨0,65537,0xd1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨191,65538,0xd77c3b8c2148b1500d77d53db8f8794100d77e0bf51a2b23900d7b6483d100492300d7bf0888bccf67200d7c40506251139100d732469a35e37f300d778dea0c564a7b00d79f2f3d863ad9500d9e914a83102dea00d5d86eca6fc5d7100db3c71a384117f200d730c6c6292fe8800db91c8a585b0fbe00d77e896224ab20500dbed2b3cca9f61f00d7c72f09e87176c00dd15f6598aa453b00d7b6a23154d829e00dbb588f0dec122d00d17a13e5961d9f600d77bdb7632ed45600d77cf3c5a12c28300d77dabdf2bcfb7b00d7b5d0677429f9700d7be90b320f4ce500d7c38d308936a0300d731b9ccb447bb400d77851d343c8e3d00d79ea270049f15500d9010bdd64ea9bc00d5d7fd73a1d162800d94cd7a8c1caf2400d7307c3ea84543b00d9a6e739ca5177900d77e294c364fb4600db03a34348296a200d7c6b7344c96ddf00db22fc7c970c5a300d7b61563d33c65e00d9aa079ca33b0b400d17581abcae87b7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,65538,0xd7952897bd31c3500d7977611a9d3a450000000000000000000d744ba251a5952b00d74ef88b04feab80000000000000000000d3889045e2aabf600d5149f2c2b0b8e700dbc818ac427c81500d79e38f2f263afc00dbdaa6e8105e93f00d7ab2b670efc9e700dbd6104bfbb9aee00d79908d94de658b00dba9d51e9cbd4b800d7558d261572b4500db303b0da27637000d54dc221401736000d5d0f694390e30400cf040cbcbbf39930000000000000000000d793ca2d88419c300d7961719401127b0000000000000000000d742b0b8966f16500d74cecb7a50251b0000000000000000000d37afb1e07657da00d50dbee8ecf3f0a00d9e5c147808367f00d79d556898c277500d9fa7587098c7cc00d7aa1c252ac965200d9f6912a18dce9800d797a98001c767b00d9c8935229157e300d7537fcc8a7bb7900d945db7e35189b400d546d4988ea8c0f00d3dc1b4ccdd1b9f00cd6b8d36e84ae63⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨205,71082,0xd5f6ed0be34e789000000000000000000000000000000000000d53bfd33db031a5000000000000000000000000000000000000d15533c07e7bbbc00dba5b6cf69fcc9700d76ddb0743c904c00db7a78802488b9800d742cd70929b27600db3a55bec34c60200d5fa932e4cb0a6c00d9ccd9568e4fdd300d547ed20f81a87300d7f7c24e0e73b2700d1d4d9486eb64bc00d33252b138f543c00c9c93976affb05d000000000000000000000000000000000000d5ef809e7d634df000000000000000000000000000000000000d532c2dc02f0fbe000000000000000000000000000000000000d12d4407ef59eb800d9c5420df53cf1600d76b5b3db6cefb500d9981db260f6e4400d73fca5dcef888100d953f764b5d1f3000d5f323e2007e4ea00d7f48677c697cd400d53ea4a901b6d9e00d711d4d7391da1900d1ab895ba7006c600d13d5e09e6f5a2800c95ba34d747d66b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨319,78152,0xd91220aef2c952500d5a072ecfbfc3a100d7c02937449d2da00d5492acb770498900d74cfd8adf7a43700d3bee33083713f200d5ad6a98ab03f6200d1df23ac75cfeb800d38ae8c64324ae500cddb4cb751ae95800cd409200367580b00c55a5178dfafae3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨436,83471,0xd13fad83d59563500d14795a76766ce500d14cc70cec8ef0200cdfe1b981dce50d00cf20ee3797ff9f700cf343ba4cfee69b00c752d9dbe05ac1f00c9b5dafa1ca006800cb247e6edb85d0100d7ca187caf9c02700d3761a3eaa56db800d75938cd3772fea00d3120b907b4bc8c00d5cf8d8d18619d100d15050c26beedca00d505b1dfa8e342200cf407b4bc348be100d18cdd9d77014ec00cb51845a11bd08b00c9cc5e9b7de75c800c1739f657a5718900d13f788da2ddd4600d14760b134af3f600d14c9216b9d761400cdfda7b343093b100cf20b4452a9d14a00cf3401b2628bdee00c7510a8b837e93500c9b5385b5e8f15600cb242d1f7c7d57800d5f1e40572f9a5500d375e4f69c7660500d5791b68fac15e300d311e3d3e40c6da00d3fc7064b15704300d1501bcc39374db00d321224fb4f1aff00cf40415955e633200cfbbb90b1412c2f00cb51330ab2b490300c7e6d78a5a6e13c00c1725863faae414⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,87147,0xcdc13f7346bc16000cdcba81f84b80a70000000000000000000cb65101d77f93c500cb901be7f3997bc0000000000000000000c51ac0709ff7da400c725998537e704200d5643ea9be4bfa900d11e0e6bfd9376d00d5010ba67ed31bd00cf909547a47e97500d3498f6b02525ca00cdd2e17223c701d00d166cc88c7aa57100cbacaa808b3c4e000cf0fe585f64387900c7a1df5e87228b500c71086e7c92c93b00bdc5245751483990000000000000000000cdc04b65e0361eb00cdcab2d895eb5bf0000000000000000000cb63a2962a077c200cb8ea9bb5d2b6090000000000000000000c514141ed97319a00c722401f723d08000d3845d2d896a6ee00d11daeea15a4a7100d319b0fedcb8f7800cf8ff9a35eb410900d16a7522d0dbc7100cdd1eb559976c9000cf8cfc922db9fba00cbab356147a30d000cd2f185df33091b00c79e76a4df24f0600c52edc760354f9300bd942579d987c82⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨532,89213,0xcb32a18db61f82b000000000000000000000000000000000000c7f1c95cfd34f14000000000000000000000000000000000000c1e5d85f2766ae900d1fb7134b7244ed00cd93b599e0c0f6300d165bc9bcbf9e2a00cd13f48ef6607b700cfbef215b5bf60f00cb383cc75adc03800cdd890bfa5afa0d00c9116d9e8eb273c00cb550df3853871d00c3b952e562477cc00c34a422dbffe6fb00b9dc276c0d16357000000000000000000000000000000000000cb310d1ed0f602d000000000000000000000000000000000000c7ed1a069f0d024000000000000000000000000000000000000c1d09e0af05a1da00d1150c5f413fab700cd928e0bc5ec29300cf88b5a34defabb00cd12f8d898a0f8c00cdec5bd1a5a80fd00cb36a62e062d38700cd05d9781e10e9000c90f0afc356d8fc00c97cdc636a08bdf00c3ae110fc61598100c1678c77956867c00b99f0c595deb964⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨506,90782,0xcd769302126310100cb0d2035d0f99a400cd0483b453fab8b00c9678265b6813e300cb3dc95ee8c0e1a00c786fd8ffd7cd7200c94335b0f6a7db200c53a19b10d64c1f00c5ac72fbba7f0f400bf76f85d39fcbfe00bd972c8be21edf600b579976e5df1b20⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨412,92698,0xc3aeacfc4538b6600c3bc82e6eb4935900c3c59921acab30900c10c8a078855f8300c138f475a328dbb00c152432ceb5448a68b92b8a93fa22d6f00bb60f1e1f89e23c00bbd504ffaee498300cbb381c6bd8520300c75512408038b1300cb25510532c4b6a00c5ba7e18fc6d23900c9561fa96850dfd00c3cbc9f9e38f58d00c74410ef62fa82f00c162525616fb4a600c377dceb0cf4f3e00bd0e0772d429c1700bb4380783566d0600b30641ea7067a0d00c3b886a8ffc68aa00c3c65c93a5d709d00c3cf72ce673904c00c1155a687cd76a700c141c4d697aa4e100c15b138ddfd5bb068b95ccb219df2b5100bb71eda88f055f600bbe600c6454bd3c00cdf4af22cbc21ce00c75b93593306c6900cd5136b549edc7400c5c313ed812234b00cb89534672bd7a600c3d5a3a69e1d2d100c97490b8367aa0c00c16b22b70b7cbcb00c5b01d2afa555cb00bd1685561f5d5f400bd73eaa232e4c3600b31e9d3c60791b3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨758,94216,0xbffc4bdd8ea4e6300c105c4545da54c60000000000000000000bd4d47fe5c17f2100bd807053bdf4e6d0000000000000000000b5eb2279f90041600b7e2a2c3296505e00c905ff1c078bef500c397a18e320219b00c75b87d46fe665900c3045e654e607d200c5905343d646b9400c10b12c7de19a7e00c37e3c0f29474f700bda28780394f38c00bfe59bea0d151e200b95411135d37bc000b7adcf16b691e5200af465041887f5080000000000000000000c10ad39a038eeba00c1128f27bc029b60000000000000000000bd6504018ff158900bd98e13c0e353c10000000000000000000b730f3db5c8cf4300b90f364645b360400cb2d34d9e96d10a00c3a812eabd9b24f00c98f8a986ae590d00c30f6b0c6decc6c00c7cc3cb9ed482ed00c117f178800ed0a00c5b7706c2e24cb800bdbb6b32a37a24300c3172467c2152b900b9738fc42d7b90700b9ee2224ccc49aa00afa2f56d798b7dc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨846,94619,0xbd33ec1ff419472000000000000000000000000000000000000b9b8cd7d9510e42000000000000000000000000000000000000b39f3eb82ac0c2d00c5346efbf10b14300bfdf05d865092f000c39825142c69f2d00bf31a273bfaf07700c1d731a958fa39c00bd3af3f2f4e7fa700bfc6d354f04ed2800b9ee7c7e62e415100bd278c85be13c6100b56c81fa22f426600b5041ea8a28e85b00ab6070a9bcd0b8b000000000000000000000000000000000000bd4da5164ec44b4000000000000000000000000000000000000b9eb4a99b092c71000000000000000000000000000000000000b50dd84d91b6aa100c76297d8058e0ca00bffed223178fba000c5d53a20c14f8df00bf476f3f12786ae00c50edb24008d96400bd54eba0f6982f600c305726acb42cf400bb11584ab4631e300bf53c7bd82161bc00b5b08e094ffed7000b72b0c7f3f627a200abed3af82202378⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨953,94638,0xc3a0eb8422e5f9800bd35aa09be2ee8c00c313b486ee4a18800bb8e1eb457d856200c13d6a7a4d1170f00b99ee914e1bfc7400bf2e69787d08a0000b744940d9e077f900bb76bf30e71c29800b1c3e3a65a2494000b342006e27e00ac00a901b318fdbaeb4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨516,107066,0xb75d4a72295b18e00b7692a00624820e00b770f64b6e352e200b38d19e9b62e6a400b3cc578bcde03dc00b3f0602d9fe8b9c68abeb00e6e32fa1b00adf999a521ac2c700af4ee69f2f47ecc00c12004e3197a91a00bb7076a7aff5ebb00bf50bca6f9e48de00b99eb96148cb81c00bd553ab78836a4900b776465b15f69bc00bb1daf31773f3a700b5039ee644ed4f500b735b556b31864700af8125b09d9e07e00af1a2066f11cd0d00a5711af0b25f860⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,105856,0xb39ceac03dad14a00b3a9861a300496f0000000000000000000aff703433f2e9f600b1208476d2f93c80000000000000000000a973cae7f359e9600ab53ea54c81beae00bd4517358025c1a00b79cbe1cc76b9ad00bb80a26551ddf1b00b5d6d1ef3a1c18f00b98d0807b64deac00b3b24fc79aa3bca00b758842afb0359600b13929844fba76300b39869371eefa5800abe033ecc4f2da700ab6214c0d2bdaeb00a1b6f289b67366c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,104949,0xaffba7491598824000000000000000000000000000000000000ad4fb389312fc6d000000000000000000000000000000000000a72be49047bcbfc00b97ae853202c3b500b3dfaaf6ed79fa100b7c4d116f4945d100b314c5f32ad4bee00b5da2ee9e7f2da500b103955cd08457800b3a24f2cb13b70800ad77117ce37dcdd00aff576c991a315d00a7fcb6490450af500a79da2ec79c6dbb009dd614d14702d08⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨402,104695,0xb5c7391485f702900b11e325e3c5cedc00b5105dde7badee000af4a80b64a96bb400b31c82396651bb100ad33f55300ec3e000afed44144fb465b00a9a81a1618eb5e500ad16caec669c4ff00a3df0afaa6397bb00a3b9ade916548aa0099c0e376cbebe17⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,105652,0xa94c95441b4d7ef00a9577b0216dd8c900a95ea33b225175c00a574ef7d1d9042d00a5b0e7f940a20ad00a5d3139c2f1b8eb689d9dfcff5081438009fc78bf0f68f7e500a12deb3bd4fb51e00b3145e043cc493900ad56e52cb3889fd00b146b61c935d8be00ab8629bedf48b4100af4e4aaeadcf8c500a96383831b571e100ad17c6cb8fd7f8f00a5e8c28be80e22e00a9279474c55fe3900a15b4becb93e544009ff9a97a719c65000973eaff91becbb7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨244,106485,0xa58c46a6eac81c100a5981fcaf9fbe5c0000000000000000000a1d8172e741dbcc00a30eff38063985f00000000000000000009b53f6a742bdcc1009d3895944803bec00af47bc6b2d35f3d00a9929b338f8004a00ad81139de2bfdf000a7c7dd71eb1702100ab8a0309f701bd600a5a060f8e5dc69d00a950b77b52d154a00a3264662dcfbc1e00a58518e7ce18d80009db72da5cb2540a009d4f22205a0a72400939504d103d38cf⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨280,106492,0xa1e869dee21f63b0000000000000000000000000000000000009f3c8caa706f1f7000000000000000000000000000000000000991a25f44a2018500ab863fa3d44375800a5dc924e769817300a9cb5ea06c7ccbe00a50ec0627a20e6c00a7d9464453af2f600a1f35d0b4be70d700a599becfdfd9f16009f61a6c0d6fc59400a1e1a2cf9d31d730099db1622e2cc727009998ecb87550332008fc5fc4ef22f957⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106532,0xa7d7ace5005870300a31e066d154690100a7155712decba8600a144937d0cacf1200a51cb45d38aa217009f294a96da37bfe00a1e56056934ff07009b935e49af5adbc009f0f1bab1f92ed40095c9112a73512fe0095bc568fcb1cbe1008b99ef68aed7767⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107191,0x9b3901178c597ce009b43135f5ad5f4b009b49cbfcbd4a3e7009759222de2bd17100979025f1280eaee0097af3fc8be85c75008f07dc3f8c6263b00918b4618a22e9650093079b566ba189f00a513cd50e7a475a009f4d1b882dc7fdd00a340c3c540679a5009d74c4087ec27c600a142e51b744997d009b4e3f6ea8ce8a7009f098e801faa5d70097c2cb6a330e655009b124447567fdf200933172a8559c14700911df35eec87f1900838f81e025da1a1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107842,0x97577e13f4bb217009762645c152f73d000000000000000000093816d9df04cbba0093c13d0773afc0d000000000000000000089bedc1d4bbc1e7008d97bf757597dcf00a12e9dab728ee47009b6c1d36f2c4fd6009f5dfcc3e46e66b00999570a7a2e6ea7009d5f507148cea79009769e0f18d25fde009b242be7ea7d3f70093eb19c6874109e00973db0f163e92d8008f3c55693c361b80089242107cdef446007bbe3f11c1c2255⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108063,0x937bcf4ac92f6c90000000000000000000000000000000000008fba043801a191f00000000000000000000000000000000000085be4f7be7d7879009d48c7dadb7417a00978b3ab1b18d3be009b7b5b8f59d95800095b70807620a40c00997b76c01f8ea6e00938547586227a7f0097388af0c6ab12e008ffb07b87dba23f0093463c1d24a02030089dbda42eb146f6007fadc506840d58700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108808,0x996088b97c290ee0093a68e539ad06490097929de1879a4b40091cf37e2a260548009589ecfb490607a008f8ccef2413ccd800933379be1fb5617008bc9329e488936a008f1051153b5efc200830358d5d4b44a80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111118,0x8b4506686b1ad0f008b575f26d82bb3d008b61c2769d822a50085c9213742986bc008732739dc8c8426008758cbf6cadb6d500794075c25c7ccd7007d87dfdb21b366f007f0c3b9aacf52bf00956a4bea6ccf1ef008fae64c3b78bea2009392004c97d02ee008dc7060135de199009173bc60e1d6ea1008b68d676ddb4065008f030fc3c67f7f30087710575a83277b0089409a764b056e0007f36f93943ff6ca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114339,0x87190e4ae64e5b600872880b4397802700000000000000000008164db58725ef0a0081f3b0ccf544716000000000000000000073e2c4a2f6e18d300799416b38dc5339009157636920db10a008b92eefb77eb75e008f70ef971349aaa00899a96f79aa3b1d008d46a6552657c4d008732bca87c011880089b4d9d185f35fb008325cf69cbdf331008522b51b836958f007b40aa8b5d1a0980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116978,0x81e25cd518cef8c0000000000000000000000000000000000007d4a7d541d4d1c70000000000000000000000000000000000006ff1d0bdb18164d008d3052db4cb83ff0087618b9980356da008b3f2c1c979905800855ed462d4bf0e8008912777463571920081f8a2846872d7000856680515447039007dc4ce512a0c189007ffa121a8a47ecc0075e3142818d38990000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118988,0x89010e9476446f100832863ef198e400008708984914772f200811fed33529e03b0083bb40fc2952c86007d8e9eba4a724ed008116434a4256364007933d32f1966a46007b79a7e5f8df40a006d29903d752755f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9519814524209939136672437708139175548370729658404634947273249551

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
