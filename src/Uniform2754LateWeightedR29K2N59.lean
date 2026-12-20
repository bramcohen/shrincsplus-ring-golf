import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,29⟩
def factors := Factors.ofNum 4282 5249 4457

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d349b4c39812b0e000000000000000000000000000000000000d549b4c39812b0e000000000000000000000000000000000000d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨57,65538,0xd57952b2125d75700d54b702f8b039a500d5f795cc95e0dba00d5ba74f8705756900d74f8d60ba80c8f00d7255867166f6a300d7bd7d5ab60c04d00d77f828d2e51ad000d9208001fa84b6900d7cac226d6d516200d91e8309d9e931500d1f11ed17974444⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨47,65538,0xd77a4c3fd0d70a300d77ce49737b457f00d77e98e93ff6cf100d73e3a6e2a6d66c00d74bc931d55a00300d75382c9f06421300d1fd62493dcbcdb00d5022c06b4c23d300d5492d8d10e9fba00db7e70e7276bbf300d75f72191f4838900db9ef9e5a4977ba00d77aca99bd66e8b00dbb01f02621a3fd00d77fc22c5f0393100db9f96f9cce805300d75869b2fc945ce00db3f4a3b68a66cf00d574a258f79731900d706c644fa0879500cd903c6ad20235600d77648e08bdbf7900d778e137f2b945400d77a9589fafbbc800d73a5d4b6dfce7800d747ec0f18e980f00d74fa5a733f3a1e00d1e558a1e5d8f6600d3f85339bd8b0ec00d5432b233aed45c00d90e94ef927d99f00d75bf4c2380908a00d9260275218b28e00d776f7a297bc18a00d932a7fdd442dd500d77bbecd1a0880800d927b19c9d913db00d7548c904023dd900d7c5f8d52a3491200d56e9fef219a7ba00d361a2f58f13abc00cd78e669923359c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨53,69230,0xd7008991a99633e00d702f8cec6e4a890000000000000000000d54318241d581b600d5545f5f6ea706a0000000000000000000cfdfea1fba3b75900d19220c783a73da00db93936dcd197e000d7613148c71f81e00db7429521059fd500d740a33063d2a7000db3eef9fe658ce300d704a43294fdd7600d9e44b22119f14100d55f95cbdac47dd00d912ef7462f906200d309747f798cccd00d31a10dc1db1e0d00cb063a8abab13ff0000000000000000000d5f384f7b6bfef800d5f85790ee557ae0000000000000000000d536df53cc9dc2c00d547fee8c87ce930000000000000000000cf943a1ae53e36f00d16a6ee9954a19600d9205d94f2065cf00d759afc04cafa9e00d90abb8fd7323e400d7395dce65478bb00d7ca857c1d24e5e00d5fba640b85b36d00d75d99d83ceb82200d5531c2c2aec27c00d58db1863b4742100d1ea151fcf45acb00cf8dd7de5c30b9500c95e3777cb11036⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨50,76802,0xd3fda92f5bae732000000000000000000000000000000000000d3171736077d5cd000000000000000000000000000000000000cdce55d94743d0300db0a7e22601f8f400d5c2012bf53a2d200d9b982c5648e1cf00d56cd769ab245a000d94de745d91177600d50155b85cb7a6000d7b773046b7454e00d32582f51fa2f9100d5a257ac28d461f00cf59457f1217e8200cf7eb7b658a619500c7353830508d206000000000000000000000000000000000000d3e05c403f0c645000000000000000000000000000000000000d1fe427c350c780000000000000000000000000000000000000cd5e0e8d59820c300d77f770d0bab33c00d5b001098eaf5b000d73eed62395959c00d55c316676b5dc300d5e3f96598743e600d3e540cf948a45f00d5400e86ebbf3b900d30d2f2b54b5a7000d331b4fa1c97ff100cf1c85637a5fe2300cd112799ec2af8200c5829d0e398191b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,82437,0xd57ae58f92a5b6100d3922c355dab6fc00d526142574071c500d32b159fcd6ae6000d39addff78ad8f100d175f74f20f68fc00d1ecf625ce7318f00cf662df7e58f9fe00cf9ce9c226e066200cb1b96621747e3800c93f761a44466cd00c17bc48a3a1c5c2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨353,86848,0xcdde2002f8b3aff00cdeb5bb4f0b582900cdf40ca5ea129f900cb569789d9e5dbe00cb893da2abceff600cba6198a63bd32400c39d0407d70b70300c70718cf7f4042600c75ee22774abd6c00d5882501273df7400d13b3b22492990300d51afd9f11a97c800cfb897312c3269100d36773ed1f814dc00cdf9f87c57a861200d1796b44a5cd79500cbb869a3e9056a100cdfd59e70d7af7600c7949c07061a1df00c70ae8b8fb0deeb00bda80a5b054bcd500cddf4968a86bec700cdec851aa06dbf300cdf5360b99cadc200cb57c254880629700cb8a686d59ef4ce00cba7445511dd7fc00c3a539bbdb3abda00c7087e05f4d35e600c760475dea3ef2d00d3faba490d0890400d13be24ce7d430700d36fbaf2659259600cfb984812a9b6f100d1d53d03ddf5a6700cdfb21e207609db00cff0f6229151f4c00cbb9946e9725b7a00cd54f3b05150b0d00c796013d7bad3a000c551c7eca939df600bdad6144c8167e1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,89935,0xcb36c30ab085cb400cb3ed078a4032b70000000000000000000c7c6e007c5e2ea000c902105026f233b0000000000000000000c15e01a22bae2de00c362d6b4561eccb00d312ab2a226db2900cdb3770c07dddf800d17ee8f482b3fb800cd2598e3663468f00cfd5948b46a8e2700cb446946df5f63000cde3a4e45a7931a00c9166d145c085f700cb5448f2b41415b00c3f77b76511b5b300c34772e397345aa00bb0a94f30c14ffa0000000000000000000cb3820bdf0123dd00cb40319c2e8d64c0000000000000000000c7c903f1b53f88700c9032e3f4452c170000000000000000000c15c7ecff663ebb00c3644816f23d7da00d163ccdd8d1105d00cdb54bdc03908d200cff2d998c8a972700cd26d5a99627bf300cf331814ce0b3b200cb45ccc226c241e00cd3e70f7cabca6a00c917929d242fe3100c9c46c2552024ab00c3f9302f67713d000c1b4f4cef2b28d500b9e70510cf4f34e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91413,0xc792a3401744c8a000000000000000000000000000000000000c5360c7d59b7c6e000000000000000000000000000000000000bf2a94f21cb6bfc00cf68f04e5ccd00500cb1c3a11b86067900cdef86530c1bd4900c9797d233e9da4b00cd2b7752500dad900c79abb84babff2900cb30c99c1f98da600c5579b77cb8c63000c7a55b1468c5e5f00c10b3ce349831ea00bf8c767cc3745fa00b71bacb9b8b0ce2000000000000000000000000000000000000c794e66d532c010000000000000000000000000000000000000c53778d3b765085000000000000000000000000000000000000bf266da85a52e6f00cdd417b5bd0cb9700cb1df3fd3ca9d0900cd4321b74f2818b00c97bb7c023b542e00cb87fe0d9d4e58900c79d0592148c97100c99176242c714cb00c5591e57649e7e700c717e5b8e8bcffc00c10a54823558a0b00bf0298016e6d64800b700434a59016da⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,92348,0xcf0621363fd9cc500c77117b5bb3281600cd63d17167d270c00c5e3d49f3ff48e700cba6ba1febc16e400c5014dceef897a500c9a0ba08a01cd2400c194cda67a2de3a00c70aebb9c001b7000bbf19f93304cd3f00bde40c1fcdb9b8000b303baa1709a6ff⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93610,0xc1193f37a92cb2800c1225a171c6263700c12854f0dea5fdb00bd6239e794a08c300bd9b77c7fa8e47300bdbc155c30148a700b5d4c19dfb4bcfb00b7e9258fd4d750800b94198435232eaa00c922bc907e5093f00c3c5791ff2d5a7100c78413da25258e200c323735c97bfc3200c5c0dc5a9ef5cf600c12c67e6302769200c3a7f730f10ea9600bdd0c7b418be9df00bff4c7f3156139b00b970bb86add0c7d00b7e4e7d2e8f4bbc00afa0f5d9fd0d52300c1193f37a92cb2800c1225a171c6263700c12854f0dea5fdb00bd6239e794a08c300bd9b77c7fa8e47300bdbc155c30148a700b5d4c19dfb4bcfb00b7e9258fd4d750800b94198435232eaa00c922bc907e5093f00c3c5791ff2d5a7100c78413da25258e200c323735c97bfc3200c5c0dc5a9ef5cf600c12c67e6302769200c3a7f730f10ea9600bdd0c7b418be9df00bff4c7f3156139b00b970bb86add0c7d00b7e4e7d2e8f4bbc00afa0f5d9fd0d523⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94506,0xbd4e54247a0434900bd584e522a145c10000000000000000000b9be38bf2f96b0600bb0066ff6d3976f0000000000000000000b365c01670f1ed900b54eaedb59d275100c558fef03abf83c00c10bf8b5eacee2d00c3c894f9c1c2eaa00bf55be54d0ed90500c306fcfa057a8b700bd5f418069e933f00bff93a74e0c878e00bb1693abe40d01700bd4778b3316ef1000b5d3b05341a9bb100b53bba062f6675b00abed15dd70b9aa50000000000000000000bd4e54247a0434900bd584e522a145c10000000000000000000b9be38bf2f96b0600bb0066ff6d3976f0000000000000000000b365c01670f1ed900b54eaedb59d275100c558fef03abf83c00c10bf8b5eacee2d00c3c894f9c1c2eaa00bf55be54d0ed90500c306fcfa057a8b700bd5f418069e933f00bff93a74e0c878e00bb1693abe40d01700bd4778b3316ef1000b5d3b05341a9bb100b53bba062f6675b00abed15dd70b9aa5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94509,0xb9999d0c6606504000000000000000000000000000000000000b72a28dcf49d2fe000000000000000000000000000000000000b127a7ddf4804d500c19640a72ac3ebc00bd3b8ac882b856b00c10d51f6f7e5e5b00bb93c0fbda079a500bf38555afafb0c100b9a2d81bccec1f500bd3031fdac1bf7900b74d695e021d70c00b9925069d1a3e7300b1f92b7027bdbb200b174a97e024e4b500a90b847eb58b16f000000000000000000000000000000000000b9999d0c6606504000000000000000000000000000000000000b72a28dcf49d2fe000000000000000000000000000000000000b127a7ddf4804d500c19640a72ac3ebc00bd3b8ac882b856b00c10d51f6f7e5e5b00bb93c0fbda079a500bf38555afafb0c100b9a2d81bccec1f500bd3031fdac1bf7900b74d695e021d70c00b9925069d1a3e7300b1f92b7027bdbb200b174a97e024e4b500a90b847eb58b16f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨582,94342,0xbde1584d886807f00b97624c6c41739400bd3f80c39ab6da100b7df2e549239f3300bb720616632a53e00b5eecb6ab5d79cf00b963bfe494effbf00b37a30ed38413d400b5bfd664691b76200addc2d9a1c807a400ad9443e745b4af700a3f8ab4c3cb43cc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,100240,0xb334aca64d3c96b00b33ead2a06645b300b3453ed63d7c96d00af6e2054a7f38b700afa892741f9e4e500afc9dfaac886b2674a7b8ff865d67abd00a9d9e4bc24a800600ab39fee836c7ab100bba3114928a38d500b71dc2ea37c65fd00bb050c444b42b1400b556c0b26a4fe0800b919bbd0d81136600b349b88c9a98ec300b5f1d128287994200afdf01764047ac300b316593d4a1bbde00ab69267d4f589f600ab0121f04ef86ad00a16b777aa3de468⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101332,0xaf72b8a5310245c00af7dacccb1542070000000000000000000abd222afcbe372a00ad0b3ce56b3d96f0000000000000000000a564ce1ff0e14f600a745eb819f7615a00b7f8f2104ff260e00b35417cd275a09500b737c1eab068b9700b194d27305aeae000b54f8f9a9cc651000af854e220c175b800b32deb26b6f2be500ad21fdf3256a90f00af702dbc73c0ab600a7c984e3e21754a00a75503c48a91456009dcceaeccc34cc8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,101522,0xabcc0c71f5e2bd6000000000000000000000000000000000000a939f4d95d39a9a000000000000000000000000000000000000a3288245965876000b5309a22315a19a00af96ffbc6e3de6700b3782520016e7fb00ade545b33a8055800b196e439943d96e00abd63d96390f9f100af72280ad9ed3f800a95e5883c885fc800abca0e1777595ab00a3f0946ad7f057300a396b3901177a790099fb2f1171a465b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,101728,0xb17515a686482ad00abedab9b6a1822300afcb801b743bc0d00ab256e36c01f20600adee69b1380c4a400a919ec76596579d00abba119e420484800a591d3e5a7f812700a9037becae3cb73009fe0eb471a3c6be009fc461b66ec70f00095ee26bcc258107⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102794,0xa53487e0e165f2300a53e81c701a63eb00a5450f1aea57d3100a16807c0b8c7b3700a1a0d9e9a92863200a1c13a1dbfd9b087499b4c5c4382d6a6009bcf1413facdb17009d31f9a45c51b7700adcb81e52e4376500a92b75fa77494c800ad1747ca8d0386800a75e889487ad53100ab26585e6007dad00a54985db78e9a3c00a7fd0fb53edd30e00a1d5c5834f5ef4a00a518a9971f555ef009d5f87d4652701f009d0709bfcb4c025009366f5700bfca73⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,103616,0xa174dcfa5a9201f00a17fcdc214fc3ea00000000000000000009dcebfc6fc7a931009f08c2256247c3800000000000000000009765e2e99509c9c00994190ce49a065900ab144813c70ac0600a564493d07a4eb600a94dced9f72a64800a39f17247bc7a8600a75ff4f98c49a0f00a1876cae9725bc200a536e6a808e7d59009f1efbd7b256c5b00a176260e326d7ac0099c1327c5a59a070099601fe3d5bfbfc008fcb5172ffd26a9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,103627,0x9dd22d7e58309580000000000000000000000000000000000009b3a2987d2241b3000000000000000000000000000000000000952ae544c378c2200a74e2b3e90296cb00a1ac062dcb8e8a600a5947a431694b10009ff467d5f7ed4fc00a3ad64072f248ef009ddc65ef09a3f9800a1801788bac512c009b5de6a00f0985b009dd54c3fac308f20095ed8baa5de2cd10095a705f259c2343008bfee750a13537e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103723,0xa39b4cb88e1f1d6009f05211e23b267400a1f110937d88874009d30b6b939823c100a106ba30227561f009b1ff81a060b5a0009dce7fab7d6fe910097955bf23b88f69009b0c88ed1d9c4e30091e6dfa323e4a300091daa516fd36a6f0087d1e598e771bb8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104390,0x9741167450f21fe00974ad7e323a80ae0097515a8c65c843d00937b3587297febd0093b27ecd5afa5830093d1bff0c7d2b4f008bc02d6dbf86b8b008df89b0e97c14ec008f429325ac9c1db009ff5ccabe4879e1009b3dc30c3cf1043009f2c7e37738cbd400996e98d9a96e6dc009d38dda90d57990009755aa437eb4fd6009b0c0a1ce84bf820093e564445abf7b700972829785ede610008f6f24fae94e1d8008df9d466866b7930085567dee5c77459⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104646,0x93885178010c70d00939346b7a7437ca00000000000000000008feedd5f43de3dc009118bab7260b5e00000000000000000000897453684593595008b63c2acc347154009d2a73d98f73d290097799894f101ea5009b655abb90bbb290095b43be036faaca009976ad5c9a1bf5e00939acb0e6a047c100974a2fc52d9b24800912e8a21feaa9fd00939030b60771dd3008be31e9b0a8545d008b5a474cc8dd6940081c1151db74112e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104073,0x8fdded77b9f34430000000000000000000000000000000000008d419dc906436590000000000000000000000000000000000008702bd3ec6318d400995cbca62f1d2250093b987b0a55c0a90097a3d9aed29f755009300d17a2b738680095bc294a3eeae80008fe824a3ad66aad00938c3075d95bb01008d65c2cc968bd22008fe1809f9d85f7b0087e98e26b7b0cd10087243d26b28128c007993d8ea1402b07⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103922,0x958e6b173d4fa02008ff827ccf9782980093df4896900d7c4008f24a5e4d4df4010091f71f46ad76055008d11bd046d601b4008fb46a480876f0200897541e1aed01f4008bdf940245ea915008340733a9b5a446007f1d382e903827d0073004f50863ae6d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105164,0x89028a9c51c6d6a00890f32a90e683e50089165d2fe2f752c0083eb7c1ac1007f1008535544ecb136ea008554a265eff97b400799dc593523a620007de8a76f41fc429007f4da7de907ad890091be3a3569ba72c008d18e8792421ef00091079570b6f5b0f008b3ea5af79ed0bf008f0a6ffd19a43a800891b3f32421c6ce008bad2bfd526c4e000856869507e98a4a008789ecefe402da1007f82775fcfb84b10075d9ce41488af7600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107095,0x850774d65c2e5d5008513021fcd4eafc00000000000000000007ff72670e5e95f100813ad34b3ed21b900000000000000000007537aba25cc5c210079f7e281086ec09008dd8f0bd452d7cd008927726513a5ca3008d11e4570270d4e008747e747c4a4a4d008b0e77452b28d6500851aadc3bb9fe4f0087aea6fe6c4c1a5008161d7b7d61d8640083a8a7e3e0afc11007b8ee0b5ff4f3e70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108353,0x810e0de7dc820d80000000000000000000000000000000000007d177aec17f14bb0000000000000000000000000000000000007141628408c0f400089e20d76e57cd3c00852ba51d1ebbe3b008913fb8a4b1c11b008348a74a9f70c2f00870d6653c0b4104008117546be4ff71b0083a9f7854bed1ff007d5296355f37498007fa6e9f1258021900772d30fbed93b9b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109328,0x85df4fb14659d7a008128cce0a5195fc00850f743f46412c8007f416432ccbe2a10083040ba45a90273007d0964c287d6709007f8a50ab85078f600791de9be7b52c12007b587d4eb31387c006d80354b7669c350000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 236194486916190107774822350771190055265537085801816113557052880

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
