import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,26⟩
def factors := Factors.ofNum 5351 10066 6042

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨580,65538,0xd5c0b4202645706000000000000000000000000000000000000d7238f4241b027b000000000000000000000000000000000000d7501d73a9426d900d905139796b510f00d3fb8d4e3be330000d95c77fd341114e00d552dad8e6e860500d9d06a0c359684c00d5c135d6037b93900db34439a43b94f800d7253219d74dfbc00db8fe302270540900d75c3d74d55bfdb00db9d13a7460bf2500cfc5d36125189ce000000000000000000000000000000000000d9118b2d9754fc1000000000000000000000000000000000000d96351525a6aecf000000000000000000000000000000000000d998f48dd5dcdff00d75dfe7266c86f100d735990ed8c517c00d7d31c45a27fbc300d79d4904f9096a800d937208ba9397d700d911dade9b2566d00d99c7510aa7548100d96553fa6132abe00db09ab18a6808d400d9a7daa1469d09100d9fe9ad50982fad00d1d47847db6881c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨847,65538,0xd97940dc9e45f7e00d93823809768dd100d998bb0784b983e00d94f3a9f01be51f00d9a80c472434b7c00d9511b541293d1000d9947965f572b8d00d92930a86d5ed5a00d92bc306f8b9fb300d71f7c23126462900d32b686693d45b300cdd0408e1af23ca⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69766,0xd794311388c328000d79a27f90ad23d700d79e12cb76b4c3100d5c5432d9ea2f5a00d5ef4974be83a1100d7039db01faf0c000cf335cbf765b83100d1e19d35967bccb00d349cccf5d3735800dd50acff52b3fb900d925adae56aefcd00dd32ce462847bed00d90706981e08a0a00dd01ad31f5c69f300d7a0be02bae2e5600db792ae246ec8cc00d70b369a0752fc400d98d24c8a4d8e2800d38043b5949d9e300d1e322b06a4d71900c91563e0ba09aec00d79530f3461fe4600d79b27d8c82ef9d00d79f12ab34117f700d5c6bb1a9e66c1c00d5f0c161be476d300d70459a69f90f2100cf398e3933f149a00d1e4b5f27546b0000d34b592dcc9ca7100dbcd961d57bc3c400d9264f758c7155300dba60bd14b9da9600d9079c98d3a5bc400db63a471c0fff5800d7a1bde2783fa1c00db0593563a3fb1d00d70bf2908734e2500d9149f681188a4200d381d01404030fc00d13a2aa44ab48ca00c91d4ad52c4d84e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨610,77608,0xd567fb574ce61c000d56dcafdd94d5040000000000000000000d35b3fbb575dca900d37b6f51d44baa10000000000000000000cbb105654ea462e00cf1e038cef3321000db9578fd59a505800d754733d61dd1fb00db4a185c0a536b600d70ec4c8d592e7c00d9e6b7f37bd91e900d571cd4dc0995a000d9343209b2c580600d390a10122abaa500d710e34560dbf9a00cfafd11e6ad239c00cd7e6a5b1bff88f00c52e8b08b8bffae0000000000000000000d569e45c8c6912400d56fb6f87b436260000000000000000000d35d8802dcb46dc00d37dc6ab088708e0000000000000000000cbbc65eaa1af3e300cf2155c4e2546f300db17fcb9c0fd3e700d7560529cec67d300d9c9d6bd6bb037f00d710127544d3cb300d952b154bfe590f00d573bb4c62d334400d7af3100b74fb1400d39301ea4970c6700d57fb2e4850f9cb00cfb36e0e7426eda00cd0d1dbfb8655a000c5236f5ed21dc49⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨639,83107,0xd30f075e15d8e66000000000000000000000000000000000000cfde0915b5de141000000000000000000000000000000000000c958cda1dc71a7400d971df8b15e5d6500d52e9e3ddcc860c00d91818ae900e03d00d3bdcc471c2cae400d77a935f5c35df700d31304cb65ba8ef00d5af389099577bb00d103678d5ff64be00d346174853a9dae00cb895e9dbcf680700c9a6c7d9502876900c106e140f5ed660000000000000000000000000000000000000d311495516e8d89000000000000000000000000000000000000cfe2a9f69381b24000000000000000000000000000000000000c95fc810b2dc50800d9009feca3ffe9b00d530d8780fc07e400d78698eb3d8cfbd00d3c138b0426a55100d708f56c2567f0800d3154b3301064bb00d52fb3ee46b4f6b00d105cc43514fed800d1cec502bfd276c00cb8deed755f54e600c92d934d126101d00c1053a08425b0a8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨713,87384,0xd5895751d75a37c00d1c9da19fd51d1b00d51b7f2ebcc9c0c00d13da414b054e0a00d365ef66248a2ea00cf66ac14fc4507900d17363405c9853600cd23d6f3f43377500cdd9cd215e5b77f00c70e0e6b92a58de00c518fbc028fa9c600bb6b8813536503d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨596,91342,0xcb7c54ea1aaca5700cb890610b15e3a400cb915c03b4c328e00c7b41c609d1f97c00c90352c81fb1f7a00c91ad657bc245483ebf4f574f87623bd00c1d06757c46f94a00c33bccb882c986600d37cb4d3e2912b200cf2c00e46cf8bb900d3036762406cb1100cd8927475c7ba6000d12faf494b1cfb700cb9709dc1d5b49500cf19b872bc7b3d900c929c223e829daf00cb2293129b54f0f00c36ef6574eb94d700c1462197ac4c3cd00b7cdc27ac13b20900cb7f91faebeddb900cb8c4321829f70600cb94991486045f000c7b9ce05b6a4b5300c9062b9aac7486400c91daf2a48e6e343ebf6aa40aa65ff9d00c1d96a4967edc9f00c3404e315488a1100d3761a772a1a6fe00cf2e0df0050a8ee00d3009943150eeaa00cd8beee2a56eeab00d12e278da270fc000cb9a46ecee9c7f800cf1bb63d2d5083800c92c9af674ec69b00cb2e76cf4de322300c37377d0207868200c14e4390759dde700b7da06122edb685⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨635,94550,0xc79e7aabef0cb6000c7ac1dbe206310c0000000000000000000c3e1edae5e198d200c51df9827b998440000000000000000000bbf133343c6b1ae00bf218d84c21d72500cfc271f43f72dc100cb5df06218d119700cf2841bcbab020c00c9b9b44595a44a600cd4dd8295d3209900c7b59e99c96ddea00cb2f897d32486ea00c53c0c8f47366f400c756e686ca80c0500bfaba57cf41361c00bd85f0f795612fd00b50f0f77bea24380000000000000000000c7a5d785876a5eb00c7b38dc3c6600180000000000000000000c3ee04fc5c62f6d00c5243f97923df050000000000000000000bd11fe93e2990ec00bf2ce58c189b3cd00cfbbb7c59109ab000cb63063aadb4e7400cf25d7ce1c7140e00c9c07271233eed700cd4cdd58c7a66fe00c7bd1baf424e29b00cb3199aab31312100c54277b83c3c90900c75fe6cffe0503700bfb7d6f4e18b0f900bd8eb75c009fa9400b51adad7e69d074⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨673,96188,0xc3c95dda751c0cd000000000000000000000000000000000000c122a60d638a4d1000000000000000000000000000000000000b9890ccc605464100cbf415e4a6a293800c781b6cf05fa3fb00cb43c49be9d761f00c5df73705ee4ecd00c968332993eb48f00c3d5505aca8833f00c7473254856275a00c14f38f2e1b2f6c00c37c7caf63a74d500bb966854bee856a00b9b2071cef4429d00b102aebc571594c000000000000000000000000000000000000c3df2eb8fba0c30000000000000000000000000000000000000c135622498ec6c7000000000000000000000000000000000000b9d4e25348386ed00cfb0438c8c2937000c790f977593364900cf17dbc9e4b8b4000c5f35532aac15d900cd3759794863b8300c3eb46891186ff200cb1ad2791eeb83300c1626db92f2411300c748e2a67a5b74d00bbbd30f0576bb0e00bd772a35fab123500b135f7f9fb4c390⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1593,96917,0xcbd3761325f12d600c3bc6b16adb71a300cb2c4fd3f03c36f00c3133498c837e7c00c94aad7765c2ec500c10c8502b4b4e5500c726748282d155500bd74974e5272ca400c3437f18c36968f00b780c5589d96f9b00b961a93094a2e1b00ad285506ccb0518⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨935,118074,0xbf02c119fab1de300bf0d58cf86cabf900bf144dc89eaf60b00b9d60c5585d623700bb17fbc8bfa509000bb3199ce974ce103eb16492c06ca45df00b3b560ac90912a200b5287d85288254800c92f58d157c872d00c36793e9c3c8b0700c73fb98a190225400c16a0758c065dd900c51d0974c63b78600bf190b260ebdd6c00c19787dc320462100bb41db4b09d4e9f00bd5add47fc1742600b5581b00816b1b300b36e24113d9d0cd00a964ec67a35b3cd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,115258,0xbb0638f1789d83500bb103f4020aea010000000000000000000b5fffa56b30d95e00b730d27fd8545500000000000000000000add56563109cbd800b108c1d501ba69200c51ed7870c569f300bf501d30dad4a0d00c33598af9accb6800bd5b207d93656ca00c11ccad0aabb96100bb1741128a6768100bdac9a3fb651c0000b7517534cfd866c00b99c5633b3c248600b189c379726f01300af7dd8913fc5ad400a584bb8f9e47907⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨320,113517,0xb7185f90683d257000000000000000000000000000000000000b330a53e0816efb000000000000000000000000000000000000ab5e6a21e50099c00c11af0d60717ee100bb4b66ef2a599ff00bf369c01e3b8d9600b95cef13c7f6be800bd24915db5defbb00b7207c9ecb311d400b9c56b2c4e2130600b360ba713e2cc9700b5c52ca3f517ff600ad6ba5533bb6d3b00ab9cd7b876ba36300a167d35097d6063⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,112660,0xbd232874f541d5d00b7538be354531fc00bb41dabf87f801f00b567fe1820772ba00b93095b699501fe00b329f942820723900b5d2e962d8b016e00af595e59e8938be00b1b7d5f7b50299700a9055f6d8577be100a785f55a372a817009d0c40b3375f9dd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,113291,0xaf143bde7908d8e00af1ec729800a83100af25b3fb0854e2100a9f9b8bff2af18f00ab2db2b6aeeac9600ab49866029abd7f3ea140c7fd09e4f7400a3bd5f8ce39e28f00a52f98ae746c5e700b930dc816b6e62f00b35fd22460f988100b74de7e4e99a6ed00b1706d566e9dcc000b535c689231130000af2a6bca3a9e04a00b1c731ecb32ee0400ab5b2ecbce4bf7500ad7e661620b713b00a5611d270a2658100a35be65a296754c0099698c30d977a3d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨243,114122,0xab1d4520b788c6900ab27ae2d57ca2820000000000000000000a711f7d823e452700a746d1782598e5300000000000000000009dde90ea9f3bc5700a113000e4ec0dea00b539cfa55d117fe00af667e0c86e1f1a00b355af312672cd000ad75955fe66511900b13ce3272225e8200ab2ef3103c4234400addbfb575e1d62300a76a2513c1a9b6d00a9bf9ae97e27b0d00a198446be06b44e009fa36dff2fda2fa0095a54eab24972c1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,114186,0xa7325444bf42b10000000000000000000000000000000000000a3460f51f3afa6b0000000000000000000000000000000000009b722fbd26d5dac00b143cf43ed477a600ab6fae35bacc46400af611424f6cb71100a980676c5aebf2200ad49dabbcd7cb5400a73af5818706a8f00a9f80f1419edbbe00a379f0efafd3ab100a5ed2724f940b90009d7eef3070a3fb6009bd233f533ecd3c00918cd2d1c348bfc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114167,0xad52d31342e991600a77e4c65cb583a700ab716e5e31e1bf800a58faaca7db7f2f00a9588856f0c478a00a345e2438693d3500a703b8faf04b37c009f7322daf7c0bdf00a1e1bfd2d67d625009917d72911107d00097ab289af559193008d1f84f5d04504f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114829,0x9f2a07f8d27cbc7009f35123906c0812009f3c70520974b96009b0da030b253b99009b403e8df76a571009b5cdc2f8a1a170008fef4bba5b82c660093be4a224b9081d00952fecdd17bdbc200a95b9fe4710395300a386a7b15d4bfd100a776f775b411a5300a192ab0debcc4da00a5568bef8892fa6009f41515a7a1578b00a1eea611f6c0e4f009b6ed7fd1bea44b009d96dea9d7b942300956328edfc56bfb00919b852982dc13d00833e01896e6ab98⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115496,0x9b23d740cf4228a009b2ec7d853690380000000000000000000970ba224059c6b2009742b07b7b9a9bb00000000000000000008b7f3c2816dff40008fbf87f4a7f8cfd00a553727c7f4cc7b009f7c06c5a0aa75400a36c3a73cd88a32009d85f16262b3fa800a14c3716adcb827009b3651deedadc73009de7a0c759cd2e0009766e8cecf3159b0099b48dc7bfc31520091660e9f5df852a008902b5c1de5651d0079d439225df1bca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115582,0x972480a7f866c9a000000000000000000000000000000000000931ea1405354594000000000000000000000000000000000000877a1e0da77bd7a00a1492a59461c443009b706268bc12052009f6131cb2a7706900997a3fd1b7bcf2d009d42be7e1e5fe9000972d390a51858080099db648eb0487b00093539ce63c890180095aa5709f3ee870008d04529037ad746007ddc2b5823a937400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115889,0x9d3e123646e97700097638fa84a2a0a5009b53b1b74cbafcf00956ab61549ba41300993281275750f1000931a7302119d4f40095b287802e3570e008f1cd74b3995d4d0091554dd3b0c7f670083b770f5539dfcc0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117641,0x8daea9ec53f18ab008dc8c83b7d7eafc008dd7920ad8022ac00890ef70c788ddc000897003a59e233bd00899fcb1bc504850007b0f7ef82197978007f4bffb0d90565c007fc67f5be216ffb00992b9a29962f5e900934cbe6d9e287390097390ab006c2d53009149e3e78087e1500950d71a4d79178b008de1a59dd14945a0091590a0be93c68b0089bdfa5b4b448cc008b78b140bbc003b008107757f2e72aaa0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120295,0x8963575dab5e23e0089787ec7ecd2b230000000000000000000838b4ff9ad6c4bd00851d7cae992de9200000000000000000007599012a883f3f4007b5658c6bd57cb00095094cfaf8c21a8008f23c871dcd4e0b00930e4c8fcb31af5008d1901b769c4ff7008fc19172d81ce4b0089867eac9020f29008d16cdfc5cf56b200855389aefcd0b520087452cc72dc0536007d0fabb0713c8680000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122585,0x8523c61ad4222600000000000000000000000000000000000007f588edf750f72c00000000000000000000000000000000000071a5c0b23b2a447008fbda06322e3f5b0089e607ef842b359008dbce27746ac7f60087c98a172072e7e008b687451ed9d54e0085327fabfbadf250087b46dc0f83adb6007fecaf7f199349e00830e16e5701131400779944893d213f50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124565,0x8b66b421312ec570085846e9dc10984700895fa64498b54bd008365fe8ee6876f50087154174c5a498f007fcc049ae4c9f6800834187d86855a03007b35291a2061801007d8543ebee0f644006df83218fed67250000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5720042205477548387266908979320276875458274420722859776299997083

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
