import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,28⟩
def factors := Factors.ofNum 4297 5341 4484

private def p28 : Recipe := ⟨0,65537,0xcfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨53,65538,0xd717b701a7a8fb400d71874f345cdaef00d718f1b3300667a00d7554511e18b8c400d75b332382f76f400d75e941d180cd8700d7285f7a62b7a2900d758357130a240b00d7722bf3f699b4400d955a2579ec87ce00d54b0d5beeaca0500d9c168e718c748500d5b302cc480fbb900db24e4e0882cbb700d71946b0e99cca600db77990022f23c200d760b8fee7b1de400dbcbc9aa31f25cd00d7820fac44fe64900dbafdcae183787d00d15be48ea8d7f4600d715201109e61fc00d715de02a80ad3600d7165ac292438c200d751e140386740700d757cf51d9d323700d75b304b6ee88c900d724084915f2f5f00d753de3fe3dd94200d76dd4c2a9d507800d5e6534fd55438400d5482343a33b79200d73ff390605e6e500d5af1bc6b90be1900d7a11145ceecd1800d716afc04bd9eed00d90b3c1739538ae00d75d552d3e8d92700d944ff92dc0fa3c00d77db87af839b7d00d91c5453969fe7d00d1310f316323dfd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨84,65538,0xd74b8aff42a648200d74d3b16d2c0e830000000000000000000d7162251b854d2700d71df682b7386f10000000000000000000d36bf477a37435600d3f4328898f138100db5ddd278c7204b00d73fd605d16890100db74be865796ab900d75225c9b7504f500db7bdb0bc9d87e700d74e62440d9beb100db643f2c8470fa400d722fc3515cc30200db095e9a994c07a00d529304840eec7f00d5abc2e955da52f00cdf128364c726800000000000000000000d743ffb108ec78900d745abf373289d50000000000000000000d70dc5fab36094200d71588c6fea0c110000000000000000000d348261079e931400d3cf0ddd49b8bd800d7f84aac9da826b00d739c573c4d6f8b00d90d0fbfa96789900d74b57c7577281100d912ae8a51ccc4100d746d0843af07bf00d9024dccd4360fd00d71a836fd6d896d00d78060ff9970fae00d51635367821c9200d32816840ae19ff00cd0c89d718ea98f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,70202,0xd5ae8f4f39fa8dd000000000000000000000000000000000000d5150c16a31950b000000000000000000000000000000000000d139b72b6d9d39400db5acbdd0f2bc5200d72e535ad225f5b00db3bf03d37534ce00d70ef9c1066d6c400db0af1652f5cb6900d5b181baa7be84600d98f0450e44025600d51eeeb0bc3459d00d7bef99c2f4ce4000d1a8e1257d919b700d31dc4648f767bc00c9a02dcdb9ded25000000000000000000000000000000000000d597cfbad6ce37e000000000000000000000000000000000000d3fe18577971a52000000000000000000000000000000000000cfe7eca6c781d7100d7f8a943d0287a700d7233c1377a809b00d7cd360827d29c000d70399157c4382e00d786d6d7a24c67100d59ab22cad7ce0d00d725500ca2e4ba900d508b215ffc6fed00d548cd45c4d188800d15eff3e14171ed00cf8fb159fcbf4e100c7f3fefcfa49005⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,77765,0xd73bd6d3d0e235700d552d6f6df783ba00d7048db8dbd736a00d50cd5eb9972b2000d587695e4c1112000d36d943a5a77ded00d3ff424cd85978d00d185d6a0f9b156e00d1de0975fc8920b00cd7170d870c2dca00cb82d935c5382a900c3daf4a053b7de0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,83489,0xd10114880a938fa00d1078c6400d41d300d10bcbe95fa95c900cd9138b8cf7919000cdc858de43f483b00cde7c1c6d356bcc00c5e9c2ee9abd2e100c949af2e9d9ab1d00c9bc0c1d44068bd00d773e113db91bbc00d32f97cb321674200d717dd53fb525d100d1bbe25423ed4f700d5764865a7bfe1600d10eb0d51683f5300d3a27f6f848115c00cdfbb03fb2db3ab00d1350d81933732a00cb0104eb95942ed00c93dfd36ef729e100bff45de16331f2500cfff59bbd3ea61e00d10624b9e035be800d10a643f3f0afdf00cd8e2f09d740de000cdc54f2f4bbc48b00cde4b817db1e81b00c5d0bc9321901b300c94591b393d595900c9b7eea23a416fa00d511e385ecce0ed00d32e2b4eabea4c700d39e5e9b53279e800d1b9c3da004edd200d316446e6805eaa00d10d492af5e596900d13989dca7a40f000cdf8a690baa2ffb00cdd54279de9c49a00c9fdec5c216341700c5c88d98a989a6800bfe4b0aa4faaf0d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨416,87469,0xcd61204661e2bff00cd6989e069202d60000000000000000000cb11b0ef4ff928500cb342921457ff600000000000000000000c392ef9f05b88d400c5af3ba70ea296100d51d6bd3253983100cfc99d4d6f6eb3100d399ea330bfa83a00cf3e989b9f8d65f00d304b376add827100cd6f60d79f9404700d118288aa68d58b00cb4b0b3e2b6b58700cd9e6f1196b168300c737351135c63ba00c57737b241b007d00bd2b3cfe1e8d8a90000000000000000000cd5cc03aecfcc9b00cd652183bf22bb60000000000000000000cb0cd76866ee74500cb2f306de98a1530000000000000000000c36e54757401b1c00c59fb993565bc7c00d1a5cbc5c168d2d00cfc509f698c723f00d13084da1b04e5a00cf3b3a8ce0426d200cf84cc477855c3000cd6af2d0583759700cda47511a4c847900cb45fec2b42459e00cb3993f03442ca800c72f10bbc2c946a00c31cf2b9c9f214b00bd06248acb5b83a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,89725,0xc9d7084ba206fda000000000000000000000000000000000000c7755d729636b46000000000000000000000000000000000000c1521495b8dc32a00d18ea6039006c3100cd3c66dd80d72bc00d1173c4284061ea00cbad63a41e1615800cf599561f087dc800c9dff00b211677200cd686493f266f7900c79c093340d98ef00c9fbfc92388155c00c33da6124048b7e00c1b839266da84c200b93411def7c2ce6000000000000000000000000000000000000c9ccb6096328d66000000000000000000000000000000000000c769d00eddaecfd000000000000000000000000000000000000c12d79604eda2cf00cf27143d27a6ef800cd370e3bf2edf4000cd9fa3bf53ac6d700cba57d854222f7c00cd0221fd472962000c9d588d5a807f3a00cb0edebad6495fd00c7902644dede0e800c780fe4bccd55ee00c32b327927a48d400bf4d5b27f2a4b8200b7ff4bc5bffb1bd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨475,91406,0xcb8637c1b4be85c00c993fae3d7be39500cb0d81f512ffb1e00c90b47c4339b3f300c945710e295be7600c71dfa38ab0136300c7461a51eada3ab00c3bdc8cc94a2b8000c3a4af0bee977fd00bddcb0bf019243400bb66344def7443700b38ef0c68048685⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93451,0xc32fdf0d38a1d3a00c339fdac3b1ec5500c340a31e5f174cd00bf69b5edd38dfef00bfa8bf51b7974e800bfccaa2f19917386ab766ce6879a6bf000b9b4adf06933f2b00bb241f05180ca5700cb3ef86eda1d2b000c5f1ce6c37f2e9000c9a96e832402c8500c53f4008465009c00c7e8c0e2121dc5900c3452a4d641659500c5c3a4be8f025b200bfe374ea5b71ab800c1eeeed71430ec000bb5146a9f5d5c1700b974be0d499b8ff00b1202a0a961553700c335440c3dbf2ac00c33f62ab403c1c700c346081d6434a3f00bf731397047e2d400bfb21cfae8877cf00bfd607d84a81a1e6ab79aaa9dd3879e900b9c52a14fdbcf2700bb2c5d17625125600cd4e13f31a31ccd00c5f9234d5dbb6ae00cbbd94df1a176a700c5440882a9fdae200c9ffe704c7396e900c34a8f4c6933b0600c7d908ec158857800bfecd2938c61d9e00c5032ff38202de800bb5984bc401a41800bb86658daab80e100b1359d70c292fcb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨621,95128,0xbf597ae3a9fdbd000bf645e18364740a0000000000000000000bbae9da8324929900bbf5aa21207a7090000000000000000000b5201a04e9da1a800b724920657d54d900c773f286ac5821400c3201c782a47ce000c5e7aa3fba70b3d00c16b22310dd00c400c513f782c992d8200bf6bf4628b23adf00c3007ddafbf747500bd1287a5a8686bf00bf36346405cb4b600b7a0f9ac8fce5ad00b5e5aae98d48f7100ad680afeeaae3250000000000000000000bf66d2388a073e500bf71d55c8ef15be0000000000000000000bbc6a8fd9e9ce2200bd073ad7a494d3f0000000000000000000b564f7f6adc364100b740d969399c48c00c98590634d41cde00c32915bb83aa91d00c7fec32fff254a900c17706f22bbd3d800c721099bdb5eec900bf798168c89c29d00c50ca3d0fb265da00bd1f2a69c971c4700c144e59f42918c500b7beced3e4e6f3e00b7fcaba1dd1a0bc00adbec169ca6bce5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95651,0xbb93aa4de9fd8a5000000000000000000000000000000000000b914788742be204000000000000000000000000000000000000b1df882baa3accd00c3a6cde3d23725500bf46bfe1c6ebcd600c3142ebd2ab511600bd9ae66090348ea00c138fdca858a31600bb9d6ee8b84494b00bf265eac0a431f800b938edcc70a9dfa00bb6f62cf2f7cb1d00b3b27df4d379dde00b321f41b814b82e00a97aad5e5b87652000000000000000000000000000000000000bbada79d011fc4c000000000000000000000000000000000000b92d1bd7270ab2e000000000000000000000000000000000000b32fb09bee7a5ce00c5bad4643c8c01f00bf5776585d0412200c5214373e05ae5000bdb175d5f782bbc00c347d0cfbd1d5d000bbb7aeb653eda9600c1344fe7f03f8d700b95272af33dcd5e00bd80c95d3f9c79c00b3f1f67c0fc2cdd00b52fafcb4ecb36400a9f99c4fbb1b22f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨825,95688,0xc1f6078fbd086e100bb8ec15513315e100c147c687b6b712400b9f86a4720bc0e300bf72b0ca68e0f8800b900086d6b106a100bd58ba3a5b81d2000b57fe9324a0841f00b99ba904312cc1500afef4df8b5bca0f00b13d7220a3bacb200a5f8ffb536bf2c0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨472,101289,0xb53db437d8de46a00b5482a0e2d6204a00b54f08c843628fe00b177d9aa48bd5df00b1b398aca31af7b00b1d5a38fdaf40436aa9d0c62e26fce6400abe96f786534d5b00ad452469bc23cef00bdbd1bb44cd181500b92d1138a6aec4400bd126b0b6e1760d00b76547346414ffe00bb24f1b58a41ef400b553b6fdbb0584f00b900b15db4451c800b1eb3db792e7c5e00b520139afd1342600ad765cdaf1109c300ad0675d01d3bea200a36412e76c98e53⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,102066,0xb17c295b3533b5e00b1877fb904672eb0000000000000000000addccb40966f99c00af1163fe9eeee180000000000000000000a7625f6760a839700a9485bd2c89072400bb0923755f10fac00b5617c9710a081900b945196a5bba0f900b3a1dee42b34f3c00b75ba8dc73509d700b18f65eea88cc2800b537799c0afea1200af28b0ec97c8cf600b17b49b39c02a5400a9d13b35378c6bb00a94adae5c3f021d009fafd0d035fe284⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,102055,0xadd5b2643519da7000000000000000000000000000000000000ab3e306cb832512000000000000000000000000000000000000a51f5f379a8f5bb00b73d389e511978700b1a3f8e31d5eb0300b585b187984f67300aff22f16efc6e1700b3a360a5791f83200ade0309f46aea0600b17b828c7395f9f00ab6370d9ca24f8400add17221d8a691b00a5eb565f20965bf00a5845a4723b10b5009bcdff38c32e038⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102234,0xb381f3e7628d28a00adfa58758c1ffb500b1d8d8e34e94b5400ad2b5121eb52d6200aff9937aa3b8f9f00ab1d76cc599582b00adc01ff6f8e5c1a00a791a2671a8f82b00ab0270cf6260c0f00a1cbdfe602a1b5200a1a0bb1c47af89a0097b69152156d1d7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,103396,0xa734580bcb128fd00a73e7204436010000a74514687dc056900a3603b88b5ee90200a39906b1f46dc5e00a3b962e929007006a9b8fac07cb56428009db57cdbcc9fe36009f21ec2e7dbb6c100afd79722fd64df500ab30c363558643c00af1cc7927aedfbf00a962408660f633000ad299a4adcff95a00a7499982cc8b18200a9fc4732664b8f600a3cdebc6e7a56c600a711431f3cd419b009f4d7c0bb12f859009ddcca6eb05a71f00953aa6e9e0f4b7a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,104339,0xa36f0dcb47b4f4200a37a09b3feedbf700000000000000000009fbd3fbddd23d86009fff5f8cc4d9d4e000000000000000000099478821dbe2055009b2c6b0950a08dc00ad185333bf60d7b00a76669534d72d0400ab501757581e45e00a59e109bb0a0be300a95ecb4beb66dae00a381b0bf008388800a7319a02048ad1400a115b515b4d386700a3679c01d296a86009ba5f66b950f5e2009b3d3b60a01c496009191141cd15067b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨308,104415,0x9fc401bb28a0add0000000000000000000000000000000000009d2a70c31e24f42000000000000000000000000000000000000970fd065ea412ad00a94e0c61beb335c00a3a851e120af84e00a790fdc50c5216400a1eba11e93635df00a5a5350fb8d37bb009fce27296b6009000a373b09713b5afb009d4d80c63a4c420009fbd40652069bd70097c8ddedec4bdfa00977f61ce50a28c6008dbda890a7e7d68⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104497,0xa5942582bc0a28c009ffd6722ed4948b00a3e47ed12be3c42009f26a1de18eb59800a1fafa8c109d53b009d1310f01ad356b009fb87f4d965263700997c61f13b757bc009bf5b8425b7a78c0093b8172658f92700093a3751f041243c008991ffb244e71fd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105150,0x99219a438d8981600992aebcb741aa0f00993123c7322b63a009545aace172a6760095798c03214ff3f009596e02731fe6a4008bfbe4ab256b98e008f7c8923c4b13de008ffb932bd28862200a1d88f4d120b929009d289478a40e21b00a1182122fd397c4009b5253387aebc0d009f1f7678ccd90be009935420a13584a5009be210f2b43b0670095a94ea7945f2600097fbe040b0c7332009126130f618fb93008f0dddafdedbda1008187863a70a4335⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105783,0x953de479b791ed7009547fa25f82bde20000000000000000000916bd2dcf97e7000091a8035575994d3000000000000000000087ae0205f253492008b8885f87382c04009f033a208ca7a1b0099442bf95ea0809009d31a64d25bd410009770013bddfdf31009b38ce6ba74533500954ee7718ae3bfc009909440b1f37b600091cf7fdb928fa3100952630713d08176008d308a084cbb6bf00871394627eba2ed0079b52fee9f6e642⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105993,0x915f98d1ebd02f10000000000000000000000000000000000008da14ee71a2593900000000000000000000000000000000000083ad7811001d3af009b19ad39ae7ec6100955fedaa38f30e700994b5ca754a4d5f00938e94f49196e5e009751f4057080bcc0091685bf3037e9f500951bd4c3773d851008ddea53fae4925a00912e1fde2038b9c0087ca14f16051059007d951d9191a061a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106722,0x972e17a31e7a1e8009178587559fca4e00955fc213398fa84008fa4a310fb1b45200935ee8e39a4f9cb008d6f67de5563c2a00911746d8258b1140089afa9db984b8a5008bf864c7569fe47007ff31f04bbb272a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108989,0x892cfbb0111774800893df869ba16e6300894796ace27bce70083af9473747b1e100852153a6f4bf4e200854587c33fa41570077345e12e32a148007b79164c36d0b48007d021c70a5729d000933685286e4d532008d7f66b141df61100915f48d9585f615008b9d446cfd0bff1008f4b315609a93cf00894e246933102f2008bd6a589f8767ac00855c66e88e590d6008728e4da62c87aa007d2b3d2dc322f170000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112150,0x8504463f6bb8c5d00851293ecc92fab600000000000000000007f50e45443f3230007fd7bf3593f118d000000000000000000071d08d0895f5985007784d726e6b08e4008f265aced5bd836008966fc3cc5ee1b4008d426d173dd4ba7008774f2492518891008b230b089c071af00851c0defb3a254b00878cd29a2b4731300811561e680453b000830d32ab3177fb200793490ddfa68df80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114741,0x7fbeb115d2336890000000000000000000000000000000000007b37fc13bffa1ed0000000000000000000000000000000000006ddf07c77b9a806008b04e311e773a0e00853b00ecc04a0b2008916f30349760b900833ead252962c5d0085e91a9bd68d7da007fd350e96eca7e9008345a52995ae15e007bab777bcf65858007dd49be9d0347ce0073d0d98d8b57f9d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116714,0x85b8be7d54af407008108157abcdc2d80083ce80c28d29119007f0589b1a6c953a00818aeff4b69a7bd007b7121a574db389007df980f4c7d730a00772294b11005ed000795db0d4bb3e06b006b1e55bd0650c0f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4392564942440447011858624335740360813998637643962290631812317637

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
